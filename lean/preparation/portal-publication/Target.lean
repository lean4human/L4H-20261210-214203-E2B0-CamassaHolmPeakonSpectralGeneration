import Mathlib

def wishpool_target_prop : Prop := (
∀ (n : ℕ), 0 < n →
  let Phase := (Fin n → ℝ) × (Fin n → ℝ)
  let chamber : Set (Fin n → ℝ) := {q | StrictMono q}
  let H : Phase → ℝ := fun z =>
    (1 / 2 : ℝ) * Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n =>
        z.2 i * z.2 j * Real.exp (-(abs (z.1 i - z.1 j)))))
  let E : ℕ → Phase → ℝ := fun k z =>
    let IplusTL : Matrix (Fin n) (Fin n) (Polynomial ℝ) := fun i j =>
      (if i = j then 1 else 0) +
        Polynomial.X * Polynomial.C (z.2 j * Real.exp (-(abs (z.1 i - z.1 j)) / 2))
    Polynomial.coeff (Matrix.det IplusTL) k
  let coordinateVector : Fin n → (Fin n → ℝ) := fun i j =>
    if j = i then 1 else 0
  let poissonBracket : (Phase → ℝ) → (Phase → ℝ) → Phase → ℝ := fun F G z =>
    Finset.univ.sum (fun i : Fin n =>
      fderiv ℝ F z (coordinateVector i, 0) * fderiv ℝ G z (0, coordinateVector i) -
      fderiv ℝ F z (0, coordinateVector i) * fderiv ℝ G z (coordinateVector i, 0))
  ∀ (S : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ),
    (∀ α ∈ S, ∀ r : ℕ, ContDiffOn ℝ r (a α) chamber) →
    let F : Phase → ℝ := fun z =>
      S.sum (fun α => a α z.1 * Finset.univ.prod (fun i : Fin n => z.2 i ^ α i))
    (∀ z : Phase, z.1 ∈ chamber → poissonBracket F H z = 0) →
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ z : Phase, z.1 ∈ chamber →
      F z = MvPolynomial.eval (fun i : Fin n => E (i.val + 1) z) P
)
