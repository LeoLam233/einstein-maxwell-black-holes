import TOD4_GRAPH_ACTUAL_OUTER_TRUE_WEAK_SLOPE_CARTESIAN_SCALE_R3
import TOD4_AF_CONTRACTION_ORTHONORMAL_PRICE_R3

open Set Filter Function Matrix
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual lapse cap yields the same v's three Cartesian
first derivatives of order −3/2. The extra power is geometric:
the true cylinder has G_ii of order −2 in these coordinates. -/
theorem actualOuter_same_lapse_cap_pays_same_height_gradient
    (x : SpaceModel) (v : SpaceModel→ℝ) (G : Matrix Ix3 Ix3 ℝ)
    (V raised θ : Ix3→ℝ) (Λ m N w σ A K T : ℝ)
    (r0 : 0<‖x‖) (lo : ‖x‖/2≤Λ) (mL : |m-Λ|≤A)
    (A0 : 0≤A) (K0 : 0≤K) (T0 : 0≤T)
    (w0 : 1≤w) (same : N=Λ*w) (cap : N≤m)
    (sy : ∀ i j,G i j=G j i)
    (pos : ∀ y : Ix3→ℝ,0≤y ⬝ᵥ (G *ᵥ y))
    (diag : ∀ i,0<G i i) (gB : ∀ i,G i i≤K/‖x‖^2)
    (raise : G *ᵥ raised=V) (pressure : (1-V ⬝ᵥ raised)*w^2=1)
    (scale : (1/8:ℝ)≤σ)
    (θB : ∀ i,|θ i|≤T*‖x‖^(-(3/2):ℝ))
    (sameV : ∀ i,V i=σ*((fderiv ℝ v x) (endUnitAxis i)+θ i)) :
    ‖fderiv ℝ v x‖≤3*(8*Real.sqrt (4*K*A)+T)*‖x‖^(-(3/2):ℝ) := by
  let r := ‖x‖
  have rp : 0<r := r0
  let q := V ⬝ᵥ raised
  have q0 : 0≤q := by
    have X := pos raised
    rw [raise,dotProduct_comm] at X
    exact X
  have hq : (1-(Real.sqrt q)^2)*w^2=1 := by
    rw [Real.sq_sqrt q0]
    exact pressure
  obtain ⟨_,_,Q,_⟩ := actualGraph_outer_velocity_from_same_lapse_bound
    Λ m N w (Real.sqrt q) r 2 A rp (by norm_num) lo A0 mL w0 (Real.sqrt_nonneg _) hq same cap
  rw [Real.sq_sqrt q0] at Q
  have qB : q≤4*A/r := Q.trans_eq (by ring)
  have SQ (i : Ix3) : |V i|≤Real.sqrt (4*K*A)*r^(-(3/2):ℝ) := by
    have ub := actualOuter_native_covector_coordinate_square_paid_by_same_metric
      G V raised i sy pos (diag i) raise
    have prod : G i i*q≤(K/r^2)*(4*A/r) :=
      mul_le_mul (gB i) qB q0 (by positivity)
    have sqpow : (r^(-(3/2):ℝ))^2=r⁻¹^3 := by
      rw [←Real.rpow_natCast,←Real.rpow_mul rp.le]
      rw [show (-(3/2):ℝ)*((2:ℕ):ℝ)=(-3:ℝ) by norm_num]
      rw [Real.rpow_neg rp.le]
      have h : r^(3:ℝ)=r^(3:ℕ) := Real.rpow_natCast r 3
      exact (congrArg Inv.inv h).trans (inv_pow r 3).symm
    have U : (V i)^2≤(Real.sqrt (4*K*A)*r^(-(3/2):ℝ))^2 := by
      apply ub.trans (prod.trans_eq ?_)
      rw [mul_pow,Real.sq_sqrt (by positivity),sqpow]
      field_simp [rp.ne']
    have J := Real.sqrt_le_sqrt U
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq (by positivity)] at J
    exact J
  have σp : 0<σ := lt_of_lt_of_le (by norm_num) scale
  have ax (i : Ix3) :
      |(fderiv ℝ v x) (endUnitAxis i)|≤(8*Real.sqrt (4*K*A)+T)*r^(-(3/2):ℝ) := by
    let d := (fderiv ℝ v x) (endUnitAxis i)
    have eq : d=V i/σ-θ i := by
      have E : V i/σ=d+θ i := (div_eq_iff σp.ne').mpr (by rw [sameV i]; ring)
      linarith only [E]
    change |d|≤_
    rw [eq]
    calc
      _≤|V i/σ|+|θ i| := abs_sub _ _
      _≤(Real.sqrt (4*K*A)*r^(-(3/2):ℝ))/(1/8:ℝ)+T*r^(-(3/2):ℝ) := by
        rw [abs_div,abs_of_pos σp]
        exact add_le_add ((div_le_div_of_nonneg_right (SQ i) σp.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) scale)) (θB i)
      _=_ := by ring
  let B := (8*Real.sqrt (4*K*A)+T)*r^(-(3/2):ℝ)
  have N : ‖fderiv ℝ v x‖≤3*B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [B]; positivity)
    intro y
    rw [Real.norm_eq_abs]
    exact originalEndCovector_axis_price _ B ax y
  exact N.trans_eq (by dsimp only [B,r]; ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_lapse_cap_pays_same_height_gradient