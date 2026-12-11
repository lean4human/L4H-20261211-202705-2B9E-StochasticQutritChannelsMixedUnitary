import Mathlib

open scoped BigOperators ComplexOrder Matrix

def wishpool_target_prop : Prop :=
  let Mat := Matrix (Fin 3) (Fin 3) ℂ
  let isCompletelyPositive (Phi : Mat →ₗ[ℂ] Mat) : Prop :=
    ∀ (n : ℕ) ⦃X : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ⦄,
      let tensorBasis := (Matrix.stdBasis ℂ (Fin 3) (Fin 3)).tensorProduct
        (Matrix.stdBasis ℂ (Fin n) (Fin n))
      let tensorMatrix := LinearMap.toMatrix tensorBasis tensorBasis
        (TensorProduct.map Phi (LinearMap.id :
          Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ))
      let reindex := Equiv.prodProdProdComm (Fin 3) (Fin 3) (Fin n) (Fin n)
      let matrixBasis := Matrix.stdBasis ℂ (Fin 3 × Fin n) (Fin 3 × Fin n)
      let amplification := Matrix.toLin matrixBasis matrixBasis
        (Matrix.reindex reindex reindex tensorMatrix)
      X.PosSemidef → (amplification X).PosSemidef
  let colIdentity : Fin 3 × Fin 3 → ℂ := fun p => if p.1 = p.2 then 1 else 0
  let isStochastic (Phi : Mat →ₗ[ℂ] Mat) : Prop :=
    let choi : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      (((3 : ℕ) : ℂ)⁻¹) •
        (fun p q : Fin 3 × Fin 3 => Phi (Matrix.single p.2 q.2 1) p.1 q.1)
    (isCompletelyPositive Phi ∧ (∀ X, Matrix.trace (Phi X) = Matrix.trace X)) ∧
      (∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
        choi *ᵥ colIdentity = (lam : ℂ) • colIdentity)
  ∀ Phi : Mat →ₗ[ℂ] Mat, isStochastic Phi →
    ∃ m : ℕ, ∃ p : Fin m → ℝ, ∃ U : Fin m → Mat,
      0 < m ∧
      (∀ i, 0 ≤ p i) ∧
      (∑ i, p i) = 1 ∧
      (∀ i, U i * (U i).conjTranspose = 1 ∧ (U i).conjTranspose * U i = 1) ∧
      ∀ X, Phi X = ∑ i, p i • (U i * X * (U i).conjTranspose)
