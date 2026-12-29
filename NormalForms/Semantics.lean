import NormalForms.Syntax
import Mathlib.Data.Set.Basic
set_option linter.style.longLine false

/-!
# Propositional semantics

Valuations and formula evaluation, together with satisfiability, logical consequence,
validity and equivalence, and their basic properties.
-/


universe u

abbrev Val (α : Type u) := α → Bool

namespace Val

variable {α : Type u}

def eval : Formula α → Val α → Bool
  | Formula.var i, v    => v i
  | Formula.neg φ , v   => !(eval φ v)
  | Formula.conj φ ψ, v => ((eval φ v) && (eval ψ v))
  | Formula.disj φ ψ, v => (eval φ v) || (eval ψ v)
  | Formula.imp φ ψ, v  => !(eval φ v) || (eval ψ v)
  | Formula.iff φ ψ, v  => (eval φ v) == (eval ψ v)


instance : CoeFun (Val α) (fun _ => Formula α → Bool) where
  coe v ϕ := eval ϕ v

notation "⟦" ϕ " , " v "⟧" => eval ϕ v

@[simp]
lemma bivalence_one (v : Val α) (ϕ : Formula α) :
    ⟦ ϕ , v ⟧ ≠ true → ⟦ ϕ , v ⟧ = false := by
      intro h
      exact Bool.eq_false_iff.mpr h

@[simp]
lemma bivalence_two (v : Val α) (ϕ : Formula α) :
    ⟦ ϕ , v ⟧ ≠ false → ⟦ ϕ , v ⟧ = true := by
      exact Bool.ne_false_iff.mp

@[simp]
lemma neg_true (ϕ : Formula α) (v : Val α) :
    ⟦¬ϕ , v⟧ = true ↔ (⟦ϕ , v⟧ = false) := by
      rw [eval, Bool.not_eq_true']

@[simp]
lemma neg_false (ϕ : Formula α) (v : Val α) :
    ⟦¬ϕ , v⟧ = false ↔ (⟦ϕ , v⟧ = true) := by
      rw [eval, Bool.not_eq_false']

@[simp]
lemma conj_true (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ∧ ψ , v⟧ = true ↔ (⟦ϕ , v⟧ = true) ∧ (⟦ψ , v⟧ = true) := by
      rw [eval,
        Bool.and_eq_true_iff]

@[simp]
lemma conj_false (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ∧ ψ , v⟧ = false ↔ (⟦ϕ , v⟧ = false) ∨ (⟦ψ , v⟧ = false) := by
      rw [eval,
        Bool.and_eq_false_iff]

@[simp]
lemma disj_true (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ∨ ψ , v⟧ = true ↔ (⟦ϕ , v⟧ = true) ∨ (⟦ψ , v⟧ = true) := by
      rw [eval, Bool.or_eq_true_iff]

@[simp]
lemma disj_false (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ∨ ψ , v⟧ = false ↔ (⟦ϕ , v⟧ = false) ∧ (⟦ψ , v⟧ = false) := by
      rw [eval, Bool.or_eq_false_iff]

@[simp]
lemma imp_true (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ → ψ , v⟧ = true ↔ (⟦ϕ , v⟧ = false) ∨ (⟦ψ , v⟧ = true) := by
      iterate rw [Val.eval]
      rw [Bool.or_eq_true_iff, Bool.not_eq_true']

@[simp]
lemma imp_false (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ → ψ , v⟧ = false ↔ (⟦ϕ , v⟧ = true) ∧ (⟦ψ , v⟧ = false) := by
      iterate rw [Val.eval]
      rw [Bool.or_eq_false_iff, Bool.not_eq_false']

@[simp]
lemma iff_true (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ↔ ψ , v⟧ = true ↔ ((⟦ϕ , v⟧ = true) ↔ (⟦ψ , v⟧ = true)) := by
      iterate rw [Val.eval]
      rw [beq_iff_eq]
      exact Bool.eq_iff_iff

@[simp]
lemma iff_false (ϕ ψ : Formula α) (v : Val α) :
    ⟦ϕ ↔ ψ , v⟧ = false ↔ ((⟦ϕ , v⟧ = true) ↔ (⟦ψ , v⟧ = false)) := by
      iterate rw [Val.eval]
      rw [beq_eq_false_iff_ne]
      rw [← Bool.not_eq_true]
      exact (not_congr Bool.eq_iff_iff).trans
        (Decidable.not_iff.trans (Decidable.not_iff_comm.trans Iff.comm))

end Val

def Sat {α : Type u} (Γ : Set (Formula α)) : Prop :=
  ∃ v : Val α, (∀ψ ∈ Γ, ⟦ψ , v⟧ = true)

namespace Sat

variable {α : Type u}


lemma truth_monotone {v : Val α} {Γ Δ : Set (Formula α)} (h : Γ ⊆ Δ) (g : ∀ ψ ∈ Δ, ⟦ψ , v⟧ = true) :
    ∀ψ ∈  Γ, ⟦ψ , v ⟧ = true := by
      rw [Set.subset_def] at h
      intro ψ hψ
      have hψ' : ψ ∈ Δ := h ψ hψ
      exact g ψ hψ'

lemma not_sat_iff_some_false (Γ : Set (Formula α)) : ¬ Sat Γ ↔ ∀ v : Val α, ∃ ψ ∈ Γ, ⟦ψ , v⟧ = false := by
      constructor
      · intro h v
        by_contra h'
        apply h
        refine ⟨v, ?_⟩
        intro ψ hψ
        apply Val.bivalence_two v ψ
        intro hfalse
        exact h' ⟨ψ, hψ, hfalse⟩
      · intro h ⟨v, hv⟩
        obtain ⟨ψ, hψ, hfalse⟩ := h v
        rw [hv ψ hψ] at hfalse
        exact Bool.false_ne_true hfalse.symm


lemma sat_monotone {Γ Δ : Set (Formula α)} (h : Sat Δ) (g : Γ ⊆ Δ) : Sat Γ := by
   obtain ⟨v, hv⟩ := h
   apply Exists.intro v
   exact truth_monotone g hv

end Sat

-- # Logical Consequence

def Consequence {α : Type u} (Γ : Set (Formula α)) (ϕ : Formula α) : Prop :=
  ∀ v : Val α, (∀ ψ ∈ Γ, ⟦ψ , v⟧ = true) → (⟦ϕ , v⟧ = true)

notation Γ " ⊨ " ϕ => Consequence Γ ϕ
notation Γ " ⊭ " ϕ => ¬ Consequence Γ ϕ

namespace Consequence

variable {α : Type u}

lemma def_iff {Γ : Set (Formula α)} {ϕ : Formula α} :
    (Γ ⊨ ϕ) ↔ (∀ v : Val α, (∀ ψ ∈ Γ, ⟦ψ , v⟧ = true) → (⟦ϕ , v⟧ = true)) := by
  rfl

lemma consequence_iff_not_sat {Γ : Set (Formula α)} :
    ∀ ϕ : Formula α, (Γ ⊨ ϕ) ↔ ¬ Sat (Γ ∪ {¬ϕ}) := by
  intro ϕ
  constructor
  · intro h ⟨v, hv⟩
    have hfalse : ⟦ϕ , v⟧ = false :=
      (Val.neg_true ϕ v).mp (hv (¬ϕ) (Or.inr rfl))
    have htrue : ⟦ϕ , v⟧ = true :=
      h v (fun ψ hψ => hv ψ (Or.inl hψ))
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · intro h v hΓ
    by_contra hnotϕ
    have hneg : ⟦¬ϕ , v⟧ = true :=
      (Val.neg_true ϕ v).mpr (Val.bivalence_one v ϕ hnotϕ)
    apply h
    refine ⟨v, ?_⟩
    intro ψ hψ
    cases hψ with
    | inl hmem => exact hΓ ψ hmem
    | inr hmem =>
      change ψ = Formula.neg ϕ at hmem
      rw [hmem]
      exact hneg

lemma non_consequence_iff_sat {Γ : Set (Formula α)} (ϕ : Formula α) :
  (Γ ⊭ ϕ) ↔ Sat (Γ ∪ {¬ϕ}) := by
  constructor
  · intro h
    by_contra hnotSat
    have hcon : Γ ⊨ ϕ :=
      (consequence_iff_not_sat (Γ := Γ) ϕ).mpr hnotSat
    exact h hcon
  · intro hsat hcon
    have hnotSat : ¬ Sat (Γ ∪ {¬ϕ}) :=
      (consequence_iff_not_sat (Γ := Γ) ϕ).mp hcon
    exact hnotSat hsat

lemma refl {Γ : Set (Formula α)} {ϕ : Formula α} (mem : ϕ ∈ Γ) : (Γ ⊨ ϕ) := by
  intro v hΓ
  exact hΓ ϕ mem

lemma monotonicity {Γ Δ : Set (Formula α)} {ϕ : Formula α}
    (h : Γ ⊨ ϕ) (g : Γ ⊆ Δ) : (Δ ⊨ ϕ) := by
  intro v hΔ
  apply h
  intro ψ hψ
  exact hΔ ψ (g hψ)

lemma trans {Γ Δ : Set (Formula α)} {ϕ : Formula α} (h : Γ ⊨ ϕ) : ((Γ ∪ Δ) ⊨ ϕ) := by
  intro v hΔ
  apply h
  intro ψ hψ
  exact hΔ ψ (Or.inl hψ)

lemma conj_intro {Γ Δ : Set (Formula α)} {ϕ ψ : Formula α}
    (h : Γ ⊨ ϕ) (g : Δ ⊨ ψ) : ((Γ ∪ Δ) ⊨ ϕ ∧ ψ) := by
  intro v hUnion
  have hϕ : ⟦ϕ , v⟧ = true := h v (fun θ hθ => hUnion θ (Or.inl hθ))
  have hψ : ⟦ψ , v⟧ = true := g v (fun θ hθ => hUnion θ (Or.inr hθ))
  exact (Val.conj_true ϕ ψ v).mpr ⟨hϕ, hψ⟩

lemma conj_elim_left {Γ : Set (Formula α)} {ϕ ψ : Formula α} (h : Γ ⊨ ϕ ∧ ψ) :
    (Γ ⊨ ϕ) := by
  intro v hΓ
  have hconj : ⟦ϕ ∧ ψ , v⟧ = true := h v hΓ
  exact (Val.conj_true ϕ ψ v).mp hconj |>.1

lemma conj_elim_right {Γ : Set (Formula α)} {ϕ ψ : Formula α} (h : Γ ⊨ ϕ ∧ ψ) :
    (Γ ⊨ ψ) := by
  intro v hΓ
  have hconj : ⟦ϕ ∧ ψ , v⟧ = true := h v hΓ
  exact (Val.conj_true ϕ ψ v).mp hconj |>.2

lemma disj_intro_left {Γ : Set (Formula α)} {ϕ ψ : Formula α}
  (h : Γ ⊨ ϕ) : (Γ ⊨ ϕ ∨ ψ) := by
  intro v hΓ
  have hϕ : ⟦ϕ , v⟧ = true := h v hΓ
  exact (Val.disj_true ϕ ψ v).mpr (Or.inl hϕ)

lemma disj_intro_right {Γ : Set (Formula α)} {ϕ ψ : Formula α}
  (h : Γ ⊨ ψ) : (Γ ⊨ ϕ ∨ ψ) := by
  intro v hΓ
  have hψ : ⟦ψ , v⟧ = true := h v hΓ
  exact (Val.disj_true ϕ ψ v).mpr (Or.inr hψ)

lemma disj_elim {Γ Δ Ξ : Set (Formula α)} {ϕ ψ χ : Formula α}
  (h : Γ ⊨ (ϕ ∨ ψ)) (g : (Δ ∪ {ϕ}) ⊨ χ) (f : (Ξ ∪ {ψ}) ⊨ χ) : ((Γ ∪ Δ ∪ Ξ) ⊨ χ) := by
  intro v hAll
  cases (Val.disj_true ϕ ψ v).mp
      (h v (fun θ hθ => hAll θ (Or.inl (Or.inl hθ)))) with
  | inl hϕ =>
    apply g v
    intro θ hθ
    cases hθ with
    | inl hθΔ => exact hAll θ (Or.inl (Or.inr hθΔ))
    | inr hθϕ =>
      rw [hθϕ]
      exact hϕ
  | inr hψ =>
    apply f v
    intro θ hθ
    cases hθ with
    | inl hθΞ => exact hAll θ (Or.inr hθΞ)
    | inr hθψ =>
      rw [hθψ]
      exact hψ

lemma imp_intro {Γ : Set (Formula α)} {ϕ ψ : Formula α}
    (h : (Γ ∪ {ϕ}) ⊨ ψ) : (Γ ⊨ ϕ → ψ) := by
  intro v hΓ
  by_cases hϕ : ⟦ϕ , v⟧ = true
  · have hΓϕ : ∀ θ ∈ Γ ∪ {ϕ}, ⟦θ , v⟧ = true := by
      intro θ hθ
      cases hθ with
      | inl hθΓ => exact hΓ θ hθΓ
      | inr hθϕ =>
        rw [hθϕ]
        exact hϕ
    have hψ : ⟦ψ , v⟧ = true := h v hΓϕ
    exact (Val.imp_true ϕ ψ v).mpr (Or.inr hψ)
  · have hfalse : ⟦ϕ , v⟧ = false := Val.bivalence_one v ϕ hϕ
    exact (Val.imp_true ϕ ψ v).mpr (Or.inl hfalse)

lemma imp_elim {Γ Δ : Set (Formula α)} {ϕ ψ : Formula α} (h : Γ ⊨ ϕ → ψ) (g : Δ ⊨ ϕ) :
    (Γ ∪ Δ ) ⊨ ψ := by
  intro v hUnion
  have hΓ : ∀ θ ∈ Γ, ⟦θ , v⟧ = true := by
    intro θ hθ
    exact hUnion θ (Or.inl hθ)
  have hΔ : ∀ θ ∈ Δ, ⟦θ , v⟧ = true := by
    intro θ hθ
    exact hUnion θ (Or.inr hθ)
  have hImp : ⟦ϕ → ψ , v⟧ = true := h v hΓ
  have hϕ : ⟦ϕ , v⟧ = true := g v hΔ
  have hOr : ⟦ϕ , v⟧ = false ∨ ⟦ψ , v⟧ = true :=
    (Val.imp_true ϕ ψ v).mp hImp
  cases hOr with
  | inl hfalse =>
    rw [hϕ] at hfalse
    exact False.elim (Bool.false_ne_true hfalse.symm)
  | inr hψ => exact hψ


end Consequence

def Valid {α : Type u} (ϕ : Formula α) : Prop :=
  ∅ ⊨ ϕ

notation "⊨ " ϕ => Valid ϕ

namespace Valid

variable {α : Type u}

lemma vacuous_satisfiability {v : Val α} (ϕ : Formula α) : ϕ ∈ (∅ : Set (Formula α)) → ⟦ϕ , v⟧ = true := by
  rw [Set.mem_empty_iff_false]
  intro h
  apply False.elim h

@[simp]
lemma valid_iff {ϕ : Formula α} :
    (⊨ ϕ) ↔  ∀ v : Val α, ⟦ϕ , v⟧ = true := by
  constructor
  · intro h v
    apply h
    exact vacuous_satisfiability (v := v)
  · intro h v _
    exact h v

lemma bivalid_iff {ϕ : Formula α} :
    (⊨ ϕ) ↔ ¬ Sat {¬ϕ} := by
  constructor
  · intro h hsat
    obtain ⟨v, hv⟩ := hsat
    have hneg : ⟦¬ϕ , v⟧ = true := hv (¬ϕ) rfl
    have htrue : ⟦ϕ , v⟧ = true := (valid_iff.mp h) v
    have hfalse : ⟦ϕ , v⟧ = false := (Val.neg_true ϕ v).mp hneg
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · intro h
    apply (valid_iff).mpr
    intro v
    by_contra hϕ
    have hfalse : ⟦ϕ , v⟧ = false := Val.bivalence_one v ϕ hϕ
    have hneg : ⟦¬ϕ , v⟧ = true := (Val.neg_true ϕ v).mpr hfalse
    have hsat : Sat {¬ϕ} := by
      apply Exists.intro v
      intro ψ hψ
      change ψ = Formula.neg ϕ at hψ
      rw [hψ]
      exact hneg
    exact h hsat

lemma law_of_excluded_middle (ϕ : Formula α) :
    ⊨ ϕ ∨ ¬ϕ := by
  apply (valid_iff).mpr
  intro v
  apply (Val.disj_true ϕ (Formula.neg ϕ) v).mpr
  cases hϕ : ⟦ϕ , v⟧ with
  | false => exact Or.inr ((Val.neg_true ϕ v).mpr hϕ)
  | true => exact Or.inl rfl

lemma law_of_non_contradiction (ϕ : Formula α) :
    ⊨ ¬(ϕ ∧ ¬ϕ) := by
  apply (valid_iff).mpr
  intro v
  apply (Val.neg_true (Formula.conj ϕ (Formula.neg ϕ)) v).mpr
  apply (Val.conj_false ϕ (Formula.neg ϕ) v).mpr
  cases hϕ : ⟦ϕ , v⟧ with
  | false => exact Or.inl rfl
  | true => exact Or.inr ((Val.neg_false ϕ v).mpr hϕ)

end Valid

def Eqv {α : Type u} (ϕ ψ : Formula α) : Prop :=
  ⊨ (ϕ ↔ ψ)

notation ϕ " ⟚ " ψ => Eqv ϕ ψ

namespace Eqv

variable {α : Type u}

lemma equivalence_to_implication (ϕ ψ : Formula α) :
    (ϕ ⟚ ψ) ↔ (⊨ (ϕ → ψ)) ∧ (⊨ (ψ → ϕ)) := by
  unfold Eqv
  constructor
  · intro h
    constructor
    · apply (Valid.valid_iff).mpr
      intro v
      have hsame : (⟦ϕ , v⟧ = true) ↔ (⟦ψ , v⟧ = true) :=
        (Val.iff_true ϕ ψ v).mp ((Valid.valid_iff.mp h) v)
      apply (Val.imp_true ϕ ψ v).mpr
      by_cases hϕ : ⟦ϕ , v⟧ = true
      · exact Or.inr (hsame.mp hϕ)
      · exact Or.inl (Val.bivalence_one v ϕ hϕ)
    · apply (Valid.valid_iff).mpr
      intro v
      have hsame : (⟦ϕ , v⟧ = true) ↔ (⟦ψ , v⟧ = true) :=
        (Val.iff_true ϕ ψ v).mp ((Valid.valid_iff.mp h) v)
      apply (Val.imp_true ψ ϕ v).mpr
      by_cases hψ : ⟦ψ , v⟧ = true
      · exact Or.inr (hsame.mpr hψ)
      · exact Or.inl (Val.bivalence_one v ψ hψ)
  · intro h
    apply (Valid.valid_iff).mpr
    intro v
    have hleft : ⟦ϕ → ψ , v⟧ = true := (Valid.valid_iff.mp h.1) v
    have hright : ⟦ψ → ϕ , v⟧ = true := (Valid.valid_iff.mp h.2) v
    have hϕψ : (⟦ϕ , v⟧ = true) → (⟦ψ , v⟧ = true) := by
      intro hϕ
      have hOr := (Val.imp_true ϕ ψ v).mp hleft
      cases hOr with
      | inl hfalse =>
        have hbad : false = true := hfalse.symm.trans hϕ
        exact False.elim (Bool.false_ne_true hbad)
      | inr hψ => exact hψ
    have hψϕ : (⟦ψ , v⟧ = true) → (⟦ϕ , v⟧ = true) := by
      intro hψ
      have hOr := (Val.imp_true ψ ϕ v).mp hright
      cases hOr with
      | inl hfalse =>
        have hbad : false = true := hfalse.symm.trans hψ
        exact False.elim (Bool.false_ne_true hbad)
      | inr hϕ => exact hϕ
    exact (Val.iff_true ϕ ψ v).mpr ⟨hϕψ, hψϕ⟩

@[simp]
lemma refl (ϕ : Formula α) : ϕ ⟚ ϕ := by
  unfold Eqv
  apply (Valid.valid_iff).mpr
  intro v
  iterate rw [Val.eval]
  cases hϕ : ⟦ϕ , v⟧ <;> rfl

lemma symm {ϕ ψ : Formula α} (h : ϕ ⟚ ψ) : ψ ⟚ ϕ := by
  unfold Eqv at h ⊢
  apply (Valid.valid_iff).mpr
  intro v
  have hsame : (⟦ϕ , v⟧ = true) ↔ (⟦ψ , v⟧ = true) :=
    (Val.iff_true ϕ ψ v).mp ((Valid.valid_iff.mp h) v)
  exact (Val.iff_true ψ ϕ v).mpr hsame.symm

lemma iff_negation {ϕ ψ : Formula α} (h : ϕ ⟚ ψ) : (¬ϕ) ⟚ (¬ψ) := by
  unfold Eqv at h ⊢
  apply (Valid.valid_iff).mpr
  intro v
  have hiff : ⟦ϕ ↔ ψ , v⟧ = true := (Valid.valid_iff.mp h) v
  iterate rw [Val.eval] at hiff
  cases hϕ : ⟦ϕ , v⟧ <;> cases hψ : ⟦ψ , v⟧
  · rw [hϕ, hψ] at hiff
    iterate rw [Val.eval]
    rw [hϕ, hψ]
    rfl
  · rw [hϕ, hψ] at hiff
    exact False.elim (Bool.false_ne_true hiff)
  · rw [hϕ, hψ] at hiff
    exact False.elim (Bool.false_ne_true hiff)
  · rw [hϕ, hψ] at hiff
    iterate rw [Val.eval]
    rw [hϕ, hψ]
    rfl

lemma iff_conjunction {ϕ₁ ϕ₂ ψ₁ ψ₂ : Formula α}
    (h₁ : ϕ₁ ⟚ ψ₁) (h₂ : ϕ₂ ⟚ ψ₂) :
    (ϕ₁ ∧ ϕ₂) ⟚ (ψ₁ ∧ ψ₂) := by
  unfold Eqv at h₁ h₂ ⊢
  apply (Valid.valid_iff).mpr
  intro v
  have hiff₁ : (⟦ϕ₁ , v⟧ = true) ↔ (⟦ψ₁ , v⟧ = true) := by
    apply (Val.iff_true ϕ₁ ψ₁ v).mp
    exact (Valid.valid_iff.mp h₁) v
  have hiff₂ : (⟦ϕ₂ , v⟧ = true) ↔ (⟦ψ₂ , v⟧ = true) := by
    apply (Val.iff_true ϕ₂ ψ₂ v).mp
    exact (Valid.valid_iff.mp h₂) v
  have hconj :
      (⟦ϕ₁ ∧ ϕ₂ , v⟧ = true) ↔
      (⟦ψ₁ ∧ ψ₂ , v⟧ = true) := by
    constructor
    · intro h
      obtain ⟨hϕ₁, hϕ₂⟩ := (Val.conj_true ϕ₁ ϕ₂ v).mp h
      exact (Val.conj_true ψ₁ ψ₂ v).mpr
        ⟨hiff₁.mp hϕ₁, hiff₂.mp hϕ₂⟩
    · intro h
      obtain ⟨hψ₁, hψ₂⟩ := (Val.conj_true ψ₁ ψ₂ v).mp h
      exact (Val.conj_true ϕ₁ ϕ₂ v).mpr
        ⟨hiff₁.mpr hψ₁, hiff₂.mpr hψ₂⟩
  exact (Val.iff_true (ϕ₁ ∧ ϕ₂) (ψ₁ ∧ ψ₂) v).mpr hconj

end Eqv
