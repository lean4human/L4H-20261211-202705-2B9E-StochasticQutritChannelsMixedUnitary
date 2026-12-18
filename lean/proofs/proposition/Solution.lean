import Target

/-
Disproof of the qutrit case of the stochastic-implies-mixed-unitary question.
The counterexample channel X ↦ ½X + ½DXD + ⅜E₀₁XE₁₀ + ⅜E₀₂XE₂₀ with D = diag(1, -½, -½)
is completely positive, trace preserving and stochastic with Choi eigenvalue ½ on the
maximally entangled vector, but (Φ 1)₀₀ = 7/4, so Φ is not unital and hence not mixed
unitary. The channel and the unitality argument are adapted from TrureTuring
D5/S3/QuantumChannels/QutritStochasticNonunitalRefutation.lean at commit
4c0789770a8da1961b162267b01997b7b64a9581 (Apache-2.0). Complete positivity is proved
here directly for the target's tensor-amplification encoding.
-/

open scoped BigOperators ComplexOrder Matrix
theorem QutritChannel.stdBasis_repr {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (X : Matrix m k ℂ) (i : m) (j : k) :
    (Matrix.stdBasis ℂ m k).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

theorem QutritChannel.toLin_entry {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (M : Matrix (m × m) (k × k) ℂ) (X : Matrix k k ℂ) (a b : m) :
    Matrix.toLin (Matrix.stdBasis ℂ k k) (Matrix.stdBasis ℂ m m) M X a b =
      ∑ q : k × k, M (a, b) q * X q.1 q.2 := by
  rw [← QutritChannel.stdBasis_repr (m := m) (k := m) (Matrix.toLin (Matrix.stdBasis ℂ k k) (Matrix.stdBasis ℂ m m) M X) a b,
    ← LinearMap.toMatrix_mulVec_repr (Matrix.stdBasis ℂ k k) (Matrix.stdBasis ℂ m m),
    LinearMap.toMatrix_toLin]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← QutritChannel.stdBasis_repr X q.1 q.2]

noncomputable def QutritChannel.amplify (Phi : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (n : ℕ) :
    Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ →ₗ[ℂ] Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ :=
  Matrix.toLin (Matrix.stdBasis ℂ (Fin 3 × Fin n) (Fin 3 × Fin n))
    (Matrix.stdBasis ℂ (Fin 3 × Fin n) (Fin 3 × Fin n))
    (Matrix.reindex (Equiv.prodProdProdComm (Fin 3) (Fin 3) (Fin n) (Fin n))
      (Equiv.prodProdProdComm (Fin 3) (Fin 3) (Fin n) (Fin n))
      (LinearMap.toMatrix
        ((Matrix.stdBasis ℂ (Fin 3) (Fin 3)).tensorProduct (Matrix.stdBasis ℂ (Fin n) (Fin n)))
        ((Matrix.stdBasis ℂ (Fin 3) (Fin 3)).tensorProduct (Matrix.stdBasis ℂ (Fin n) (Fin n)))
        (TensorProduct.map Phi
          (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ))))

theorem QutritChannel.amplify_apply (Phi : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ)
    (n : ℕ) (X : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) (a b : Fin 3 × Fin n) :
    QutritChannel.amplify Phi n X a b =
      ∑ i : Fin 3, ∑ j : Fin 3, Phi (Matrix.single i j 1) a.1 b.1 * X (i, a.2) (j, b.2) := by
  rw [QutritChannel.amplify, QutritChannel.toLin_entry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.tensorProduct_apply', TensorProduct.map_tmul, LinearMap.id_apply,
    Fintype.sum_prod_type]
  simp only [Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, QutritChannel.stdBasis_repr, Matrix.stdBasis_eq_single,
    Matrix.single_apply, smul_eq_mul]
  simp [ite_and, Finset.sum_ite_irrel]

/-- Kraus weights. -/
noncomputable def QutritChannel.weight : Fin 4 → ℝ := ![1/2, 1/2, 3/8, 3/8]

/-- Kraus matrices: the identity, diag(1, -1/2, -1/2), E₀₁ and E₀₂. -/
noncomputable def QutritChannel.kraus : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := ![
  !![1, 0, 0; 0, 1, 0; 0, 0, 1],
  !![1, 0, 0; 0, -1/2, 0; 0, 0, -1/2],
  !![0, 1, 0; 0, 0, 0; 0, 0, 0],
  !![0, 0, 1; 0, 0, 0; 0, 0, 0]]

/-- The qutrit channel X ↦ Σ wᵣ Bᵣ X Bᵣᴴ. -/
noncomputable def QutritChannel.Phi : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun X := ∑ r : Fin 4, ((QutritChannel.weight r : ℝ) : ℂ) • (QutritChannel.kraus r * X * (QutritChannel.kraus r)ᴴ)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum, smul_smul,
      mul_comm c]

theorem QutritChannel.Phi_apply (X : Matrix (Fin 3) (Fin 3) ℂ) :
    QutritChannel.Phi X = ∑ r : Fin 4, ((QutritChannel.weight r : ℝ) : ℂ) • (QutritChannel.kraus r * X * (QutritChannel.kraus r)ᴴ) := rfl

theorem QutritChannel.conj_single_apply (B : Matrix (Fin 3) (Fin 3) ℂ) (i j a b : Fin 3) :
    (B * Matrix.single i j (1 : ℂ) * Bᴴ : Matrix (Fin 3) (Fin 3) ℂ) a b = B a i * star (B b j) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

theorem QutritChannel.conj_kron_apply {n : ℕ} (B : Matrix (Fin 3) (Fin 3) ℂ)
    (X : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) (a b : Fin 3 × Fin n) :
    (Matrix.kronecker B (1 : Matrix (Fin n) (Fin n) ℂ) * X *
        (Matrix.kronecker B (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) a b =
      ∑ i : Fin 3, ∑ j : Fin 3, B a.1 i * X (i, a.2) (j, b.2) * star (B b.1 j) := by
  simp [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]

theorem QutritChannel.amplify_Phi (n : ℕ) (X : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ) :
    QutritChannel.amplify QutritChannel.Phi n X = ∑ r : Fin 4, ((QutritChannel.weight r : ℝ) : ℂ) •
      (Matrix.kronecker (QutritChannel.kraus r) (1 : Matrix (Fin n) (Fin n) ℂ) * X *
        (Matrix.kronecker (QutritChannel.kraus r) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) := by
  ext a b
  rw [QutritChannel.amplify_apply]
  simp only [QutritChannel.Phi_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QutritChannel.conj_single_apply,
    QutritChannel.conj_kron_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem QutritChannel.weight_nonneg (r : Fin 4) : 0 ≤ QutritChannel.weight r := by
  fin_cases r <;> norm_num [QutritChannel.weight]

theorem QutritChannel.amplify_posSemidef (n : ℕ) (X : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    (hX : X.PosSemidef) : (QutritChannel.amplify QutritChannel.Phi n X).PosSemidef := by
  rw [QutritChannel.amplify_Phi]
  refine Matrix.posSemidef_sum _ fun r _ => ?_
  exact (hX.mul_mul_conjTranspose_same _).smul (Complex.zero_le_real.mpr (QutritChannel.weight_nonneg r))

theorem QutritChannel.gram :
    ∑ r : Fin 4, ((QutritChannel.weight r : ℝ) : ℂ) • ((QutritChannel.kraus r)ᴴ * QutritChannel.kraus r) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QutritChannel.weight, QutritChannel.kraus, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

theorem QutritChannel.trace_Phi (X : Matrix (Fin 3) (Fin 3) ℂ) : (QutritChannel.Phi X).trace = X.trace := by
  have hr (r : Fin 4) : (((QutritChannel.weight r : ℝ) : ℂ) • (QutritChannel.kraus r * X * (QutritChannel.kraus r)ᴴ)).trace =
      ((((QutritChannel.weight r : ℝ) : ℂ) • ((QutritChannel.kraus r)ᴴ * QutritChannel.kraus r)) * X).trace := by
    rw [Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_cycle]
  rw [QutritChannel.Phi_apply, Matrix.trace_sum]
  simp only [hr]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, QutritChannel.gram, one_mul]

theorem QutritChannel.Phi_one_entry : QutritChannel.Phi 1 0 0 = 7 / 4 := by
  rw [QutritChannel.Phi_apply]
  simp only [Matrix.mul_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_three, smul_eq_mul]
  simp [QutritChannel.weight, QutritChannel.kraus]
  norm_num

theorem QutritChannel.choi_eigen :
    ((((3 : ℕ) : ℂ)⁻¹) •
        (fun p q : Fin 3 × Fin 3 => QutritChannel.Phi (Matrix.single p.2 q.2 1) p.1 q.1) :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *ᵥ
        (fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : ℂ) else 0) =
      (((1 / 2 : ℝ) : ℝ) : ℂ) • (fun p : Fin 3 × Fin 3 => if p.1 = p.2 then (1 : ℂ) else 0) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, QutritChannel.Phi_apply, Matrix.sum_apply,
    QutritChannel.conj_single_apply, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;>
    simp [QutritChannel.weight, QutritChannel.kraus, Fin.sum_univ_four, Fin.sum_univ_three, map_ofNat] <;> norm_num

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨m, p, U, _, _, hp1, hU, hPhi⟩ :=
    h QutritChannel.Phi ⟨⟨fun n X hX => QutritChannel.amplify_posSemidef n X hX, QutritChannel.trace_Phi⟩,
      1 / 2, by norm_num, by norm_num, QutritChannel.choi_eigen⟩
  have h1 : QutritChannel.Phi 1 = 1 := by
    rw [hPhi]
    simp only [Matrix.mul_one, (hU _).1]
    rw [← Finset.sum_smul, hp1, one_smul]
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h1
  simp only [QutritChannel.Phi_one_entry, Matrix.one_apply_eq] at h00
  norm_num at h00
