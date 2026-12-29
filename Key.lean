import Std

/-!
Anonymous item counts for transitive rationalization.
Each packet row is the chosen bundle and a feasible replacement.
No bound on the type of items or the size of a bundle.
-/
namespace ItemAudit
open Classical
noncomputable section
universe u
abbrev B (α : Type u) := α → Prop
abbrev Packet (α : Type u) := List (B α × B α)
variable {α : Type u}

def sub (a b : B α) := ∀ x, a x → b x

def bit (p : Prop) : Int := if p then 1 else 0

def gap (T : B α → Prop) : Packet α → Int
  | [] => 0
  | (a,b) :: p => bit (T a) - bit (T b) + gap T p

theorem append (T : B α → Prop) (p q : Packet α) :
    gap T (p ++ q) = gap T p + gap T q := by
  induction p with
  | nil => simp [gap]
  | cons r p ih => cases r; simp only [List.cons_append, gap, ih]; omega

theorem splitGap (p : Packet α) (T H : B α → Prop) :
    gap T p = gap (fun a => T a ∧ H a) p + gap (fun a => T a ∧ ¬ H a) p := by
  have part (a : B α) : bit (T a) = bit (T a ∧ H a) + bit (T a ∧ ¬H a) := by
    by_cases e : H a <;> simp [e, bit]
  induction p with
  | nil => simp [gap]
  | cons r p ih =>
    obtain ⟨a,b⟩ := r
    simp only [gap]
    have := part a
    have := part b
    omega

def support (p : Packet α) := p.map Prod.fst ++ p.map Prod.snd

theorem emptyGap (p : Packet α) (T : B α → Prop)
    (h : ∀ a ∈ support p, ¬ T a) : gap T p = 0 := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    obtain ⟨a,b⟩ := r
    have ha := h a (by simp [support])
    have hb := h b (by simp [support])
    have ht : gap T p = 0 := ih (by
      intro x hx
      apply h
      simp only [support, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
      exact hx.imp Or.inr Or.inr)
    simp [gap, bit, ha, hb, ht]

def atom (p : Packet α) (a : B α) := gap (fun b => b = a) p

theorem findAtom (p : Packet α) (T : B α → Prop) (ne : gap T p ≠ 0) :
    ∃ a, T a ∧ atom p a ≠ 0 := by
  suffices ∀ L : List (B α), (∀ a ∈ support p, T a → a ∈ L) →
      ∃ a, T a ∧ atom p a ≠ 0 from this (support p) (fun _ ha _ => ha)
  intro L
  induction L generalizing T with
  | nil =>
    intro h
    exact (ne (emptyGap p T (fun a ha ta => by simpa using h a ha ta))).elim
  | cons a L ih =>
    intro h
    have e := splitGap p T (fun b => b = a)
    by_cases hz : gap (fun b => T b ∧ b = a) p = 0
    · apply ih (fun b => T b ∧ ¬b = a) (fun hn => ne (e.trans (by rw [hz, hn]; rfl))) (fun b hb tb =>
        (List.mem_cons.mp (h b hb tb.1)).resolve_left tb.2) |>.imp
      exact fun _ j => ⟨j.1.1, j.2⟩
    · have ta : T a := by
        apply Classical.byContradiction; intro f
        exact hz (emptyGap _ _ (fun b _ j => f (j.2 ▸ j.1)))
      have eq : (fun b => T b ∧ b = a) = (fun b => b = a) := by
        funext b
        exact propext ⟨And.right, fun hba => ⟨hba.symm ▸ ta, hba⟩⟩
      rw [eq] at hz
      exact ⟨a, ta, hz⟩

def has (s : List α) (b : B α) := ∀ x ∈ s, b x

def low (p : Packet α) (H : B α → Prop) (k : Nat) :=
  ∀ s : List α, s.length ≤ k → gap (fun b => H b ∧ has s b) p = 0

def cover (p : Packet α) (H : B α → Prop) (L : List (B α)) :=
  ∀ r ∈ p, H r.1 → r.1 ∈ L

theorem oneSided (T : B α → Prop) (p : Packet α)
    (h : ∀ r ∈ p, ¬ T r.1) : gap T p ≤ 0 := by
  induction p with
  | nil => exact Int.le_refl _
  | cons r p ih =>
    obtain ⟨a,b⟩ := r
    have ha : ¬T a := h (a,b) (by simp)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    by_cases e : T b <;> simp [gap, bit, ha, e] <;> omega

theorem branches (p : Packet α) (H : B α → Prop) (z : gap H p = 0)
    (a : B α) (ha : H a) (na : atom p a ≠ 0) :
    ∃ x, (∃ b, (H b ∧ b x) ∧ atom p b ≠ 0) ∧
      (∃ b, (H b ∧ ¬ b x) ∧ atom p b ≠ 0) := by
  have e := splitGap p H (fun b => b = a)
  have eq : (fun b => H b ∧ b = a) = (fun b => b = a) := by
    funext b
    exact propext ⟨And.right, fun hba => ⟨hba.symm ▸ ha, hba⟩⟩
  rw [eq] at e
  unfold atom at na
  obtain ⟨b,⟨hb,ba⟩,nb⟩ := findAtom p (fun b => H b ∧ ¬b = a) (by omega)
  have d : ∃ x, ¬ (b x ↔ a x) := by
    apply Classical.byContradiction; intro f
    exact ba (funext fun x => propext (by apply Classical.byContradiction; intro h; exact f ⟨x,h⟩))
  obtain ⟨x,hx⟩ := d
  by_cases ax : a x
  · exact ⟨x, ⟨a,⟨ha,ax⟩,na⟩, ⟨b,⟨hb,fun bx => hx (iff_of_true bx ax)⟩,nb⟩⟩
  · have bx : b x := by apply Classical.byContradiction; intro f; exact hx (iff_of_false f ax)
    exact ⟨x, ⟨b,⟨hb,bx⟩,nb⟩, ⟨a,⟨ha,ax⟩,na⟩⟩

theorem sparse (p : Packet α) (k : Nat) (H : B α → Prop) (L : List (B α))
    (c : cover p H L) (z : low p H k) (live : ∃ a, H a ∧ atom p a ≠ 0) :
    2^k ≤ L.length := by
  have total : gap H p = 0 := by simpa [has] using z [] (Nat.zero_le k)
  obtain ⟨a,ha,na⟩ := live
  induction k generalizing H L a with
  | zero =>
    cases L with
    | cons => simp
    | nil =>
      have e := splitGap p H (fun b => b = a)
      have eq : (fun b => H b ∧ b = a) = (fun b => b = a) := by
        funext b
        exact propext ⟨And.right, fun hba => ⟨hba.symm ▸ ha, hba⟩⟩
      rw [eq] at e
      have no : ∀ r ∈ p, ¬ H r.1 := fun r hr h => by simpa using c r hr h
      have h1 := oneSided (fun b => b = a) p (fun r hr he => no r hr (he.symm ▸ ha))
      have h2 := oneSided (fun b => H b ∧ ¬b = a) p (fun r hr j => no r hr j.1)
      unfold atom at na
      omega
  | succ k ih =>
    obtain ⟨x,⟨b,hb,nb⟩,⟨d,hd,nd⟩⟩ := branches p H total a ha na
    have pos : low p (fun a => H a ∧ a x) k := by
      intro s hs
      simpa [has, and_assoc] using z (x::s) (by simpa)
    have neg : low p (fun a => H a ∧ ¬a x) k := by
      intro s hs
      have e := splitGap p (fun b => H b ∧ has s b) (fun b => b x)
      rw [z s (by omega)] at e
      have t : gap (fun b => (H b ∧ has s b) ∧ b x) p = 0 := by
        simpa [and_assoc, and_comm, and_left_comm] using pos s hs
      rw [t, Int.zero_add] at e
      simpa [and_assoc, and_comm, and_left_comm] using e.symm
    let f := fun a : B α => decide (a x)
    have left : cover p (fun a => H a ∧ a x) (L.filter f) := by
      intro r hr j
      exact List.mem_filter.mpr ⟨c r hr j.1, by simp [f,j.2]⟩
    have right : cover p (fun a => H a ∧ ¬ a x) (L.filter (fun a => !f a)) := by
      intro r hr j
      exact List.mem_filter.mpr ⟨c r hr j.1, by simp [f,j.2]⟩
    have len : (L.filter f).length + (L.filter (fun a => !f a)).length = L.length := by
      clear left right c
      induction L with
      | nil => rfl
      | cons j L q => cases g : f j <;> simp [g] <;> omega
    have l := ih _ _ left pos (by simpa [has] using pos [] (Nat.zero_le k)) b hb nb
    have r := ih _ _ right neg (by simpa [has] using neg [] (Nat.zero_le k)) d hd nd
    rw [Nat.pow_succ]
    omega

def legal (C : B α → B α) (p : Packet α) :=
  ∀ r ∈ p, ∃ Y, r.1 = C Y ∧ sub r.2 Y

def trivialRows (p : Packet α) := ∀ r ∈ p, r.1 = r.2

def Audit (C : B α → B α) :=
  ∀ (p : Packet α), legal C p → ∀ (L : List (B α)), cover p (fun _ => True) L →
    ∀ k : Nat, L.length < 2^k →
    (∀ s : List α, s.length ≤ k → gap (has s) p = 0) → trivialRows p

def Rational (C : B α → B α) :=
  ∃ R : B α → B α → Prop,
    (∀ a b d, R a b → R b d → R a d) ∧
    ∀ Y a, a = C Y ↔ sub a Y ∧ ∀ b, sub b Y → R a b

theorem recover (p : Packet α) (L : List (B α)) (c : cover p (fun _ => True) L)
    (k : Nat) (size : L.length < 2^k)
    (h : ∀ s : List α, s.length ≤ k → gap (has s) p = 0) :
    ∀ T, gap T p = 0 := by
  intro T
  apply Classical.byContradiction
  intro n
  obtain ⟨a,_,ha⟩ := findAtom p T n
  have z : low p (fun _ => True) k := by
    intro s hs
    simpa using h s hs
  exact Nat.not_le_of_lt size (sparse p k _ L c z ⟨a,trivial,ha⟩)

theorem frozen (p : Packet α) (T : B α → Prop)
    (h : ∀ r ∈ p, T r.2 → T r.1) :
    0 ≤ gap T p ∧ (gap T p = 0 → ∀ r ∈ p, T r.1 → T r.2) := by
  induction p with
  | nil => simp [gap]
  | cons r p ih =>
    obtain ⟨a,b⟩ := r
    obtain ⟨ge,rev⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have f : T b → T a := h (a,b) (by simp)
    have d : 0 ≤ bit (T a) - bit (T b) ∧ (bit (T a) - bit (T b) = 0 → T a → T b) := by
      by_cases ha : T a <;> by_cases hb : T b <;> simp_all [bit]
    simp only [gap]
    refine ⟨by omega, ?_⟩
    intro e s hs
    rcases List.mem_cons.mp hs with rfl|j
    · exact d.2 (by omega)
    · exact rev (by omega) s j

theorem audit_of_rational {C : B α → B α} (h : Rational C) : Audit C := by
  obtain ⟨R,tr,rat⟩ := h
  intro p hp L c k size z r hr
  have all := recover p L c k size z
  obtain ⟨Y,hy,feas⟩ := hp r hr
  have eq : r.2 = C Y := by
    apply (rat Y _).mpr
    refine ⟨feas, ?_⟩
    intro b hb
    have mono : ∀ s ∈ p, R s.2 b → R s.1 b := by
      intro s hs sb
      obtain ⟨Z,hz,subz⟩ := hp s hs
      exact tr _ _ _ (((rat Z _).mp hz).2 _ subz) sb
    exact (frozen p (fun a => R a b) mono).2 (all _) r hr (((rat Y _).mp hy).2 b hb)
  exact hy.trans eq.symm

/-- Composing net differences does not require aligning the rows of two packets. -/
def reaches (C : B α → B α) (a b : B α) :=
  ∃ p : Packet α, legal C p ∧ ∀ T, gap T p = bit (T a) - bit (T b)

theorem compose {C : B α → B α} {a b d : B α}
    (h : reaches C a b) (g : reaches C b d) : reaches C a d := by
  obtain ⟨p,hp,zp⟩ := h
  obtain ⟨q,hq,zq⟩ := g
  refine ⟨p++q, ?_, ?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (hp r) (hq r)
  · intro T
    rw [append,zp,zq]
    omega

theorem direct (C : B α → B α) (Y b : B α) (h : sub b Y) : reaches C (C Y) b :=
  ⟨[(C Y,b)], by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Y,rfl,h⟩, by intro T; simp [gap]⟩

theorem rigid {C : B α → B α} (test : Audit C) (p : Packet α) (hp : legal C p)
    (z : ∀ T, gap T p = 0) : trivialRows p := by
  apply test p hp (p.map Prod.fst) (fun r hr _ => List.mem_map.mpr ⟨r,hr,rfl⟩)
    (p.map Prod.fst).length (Nat.lt_two_pow_self)
  exact fun s _ => z (has s)

theorem reaches_refl (C : B α → B α) (a : B α) : reaches C a a := by
  exact ⟨[], by simp [legal], by intro T; simp [gap]⟩

/-- Opposite certificates must both consist of unchanged rows. -/
theorem reaches_antisymm {C : B α → B α} (test : Audit C) {a b : B α}
    (ab : reaches C a b) (ba : reaches C b a) : a = b := by
  obtain ⟨p,hp,zp⟩ := ab
  obtain ⟨q,hq,zq⟩ := ba
  have ok : legal C (p ++ q) := by
    intro r hr
    exact (List.mem_append.mp hr).elim (hp r) (hq r)
  have z : ∀ T, gap T (p ++ q) = 0 := by
    intro T
    rw [append, zp, zq]
    omega
  have same := rigid test _ ok z
  have forward : ∀ r ∈ p, r.1 = a → r.2 = a := by
    intro r hr e
    exact (same r (List.mem_append.mpr (.inl hr))).symm.trans e
  have h := (frozen p (fun x => x ≠ a)
    (fun r hr ne eq => ne (forward r hr eq))).1
  rw [zp] at h
  apply Classical.byContradiction
  intro ne
  simp [bit, Ne.symm ne] at h

theorem rational_of_audit {C : B α → B α} (feas : ∀ Y, sub (C Y) Y)
    (test : Audit C) : Rational C := by
  refine ⟨reaches C, fun _ _ _ => compose, ?_⟩
  intro Y a
  constructor
  · rintro rfl
    exact ⟨feas Y,direct C Y⟩
  · rintro ⟨ha,wins⟩
    obtain ⟨p,hp,zp⟩ := wins _ (feas Y)
    have hl : legal C ((C Y,a)::p) := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|j
      · exact ⟨Y,rfl,ha⟩
      · exact hp r j
    have z : ∀ T, gap T ((C Y,a)::p) = 0 := by
      intro T
      rw [gap,zp]
      omega
    exact (rigid test _ hl z (C Y,a) (by simp)).symm

theorem characterization (C : B α → B α) (feas : ∀ Y, sub (C Y) Y) :
    Rational C ↔ Audit C :=
  ⟨audit_of_rational, rational_of_audit feas⟩

end
end ItemAudit

#print axioms ItemAudit.sparse
#print axioms ItemAudit.recover
#print axioms ItemAudit.audit_of_rational
#print axioms ItemAudit.compose
#print axioms ItemAudit.rational_of_audit
#print axioms ItemAudit.reaches_refl
#print axioms ItemAudit.reaches_antisymm
#print axioms ItemAudit.characterization
