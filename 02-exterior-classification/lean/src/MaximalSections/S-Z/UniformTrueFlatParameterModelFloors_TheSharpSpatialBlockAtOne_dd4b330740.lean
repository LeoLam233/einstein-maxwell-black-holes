import C30RTod5TheTrueInstalledCartesianOuterTensorClosenessPaysAllUniformAdmissibleOldHeightChordMarginsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- The definite Cartesian spatial block and the unscaled timelike
slot give uniform secant data for the real outer graph equation.
In particular one does not infer a uniform graph pressure from
mere spacelikeness. The possible loss is controlled by integrating
the elliptic chord, using these original positive spatial prices. -/
theorem c30rTod5_uniform_floors_of_the_true_outer_flat_model_family_pay_the_same_actual_cartesian_flux_prices_after_nonlinear_cutoff
    (M:Matrix Ix4 Ix4 ℝ)(d D t T c μ:ℝ)
    (dp:0<d)(tp:0<t)(cp:0<c)
    (Dd:d≤ -M.det ∧ -M.det≤D)
    (Tt:t≤ -(M⁻¹) 0 0 ∧ -(M⁻¹) 0 0≤T)
    (cm:c≤μ)
    (ms:∀i j:Ix3,(M⁻¹) i.succ j.succ=if i=j then μ else 0)
    (mix:∀i:Ix3,(M⁻¹) i.succ 0=0):
    let δ:=min 1 (min (c/18) (min (t/2) (d/2)))
    let m₀:=Real.sqrt (d/2)
    let Mt:=Real.sqrt (1+D)
    let ma:=Real.sqrt (t/2)
    let A:=1+T
    0<δ ∧ 0<m₀ ∧ 0≤Mt ∧ 0<ma ∧ 0<A ∧
    ∀(G:Matrix Ix4 Ix4 ℝ),|G.det-M.det|<δ→
      (∀i j,|(G⁻¹) i j-(M⁻¹) i j|<δ)→∀p:SpaceModel,
      G.det<0 ∧ m₀≤Real.sqrt (-G.det) ∧ Real.sqrt (-G.det)≤Mt ∧
      0< -(G⁻¹) 0 0 ∧ -(G⁻¹) 0 0≤A ∧ ma≤Real.sqrt (-(G⁻¹) 0 0) ∧
      |-(∑i:Ix3,(G⁻¹) i.succ 0*p i)|≤3*‖p‖ ∧
      (c/2)*‖p‖^2≤∑i:Ix3,∑j:Ix3,(G⁻¹) i.succ j.succ*p i*p j:=by
  intro δ m₀ Mt ma A
  have dto:0<δ:=lt_min zero_lt_one (lt_min (by linarith only [cp]) (lt_min (by linarith only [tp]) (by linarith only [dp])))
  have mpos:0<m₀:=Real.sqrt_pos.mpr (by linarith only [dp])
  have apos:0<ma:=Real.sqrt_pos.mpr (by linarith only [tp])
  have ap:0<A:=by dsimp only [A];linarith only [tp,Tt.1,Tt.2]
  refine ⟨dto,mpos,Real.sqrt_nonneg _,apos,ap,?_⟩
  intro G hd h p
  have le₁:δ≤1:=min_le_left _ _
  have leC:δ≤c/18:=(min_le_right _ _).trans (min_le_left _ _)
  have leₜ:δ≤t/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have leₘ:δ≤d/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e₀:=abs_lt.mp hd
  have e₁:=abs_lt.mp (h 0 0)
  have dn:G.det<0:=by linarith only [e₀.2,leₘ,dp,Dd.1]
  have md₁:m₀≤Real.sqrt (-G.det):=Real.sqrt_le_sqrt (by linarith only [e₀.2,leₘ,Dd.1])
  have md₂:Real.sqrt (-G.det)≤Mt:=Real.sqrt_le_sqrt (by linarith only [e₀.1,le₁,Dd.2])
  have tn:0< -(G⁻¹) 0 0:=by linarith only [e₁.2,leₜ,tp,Tt.1]
  have ta:-(G⁻¹) 0 0≤A:=by dsimp only [A];linarith only [e₁.1,le₁,Tt.2]
  have tb:ma≤Real.sqrt (-(G⁻¹) 0 0):=Real.sqrt_le_sqrt (by linarith only [e₁.2,leₜ,Tt.1])
  have pk(i:Ix3):|p i|≤‖p‖:=by
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    rw [←pow_two,←pow_two,EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _=>sq_nonneg (‖p j‖)) (Finset.mem_univ i)
  have row(i:Ix3):|(G⁻¹) i.succ 0|≤1:=by
    have q:=h i.succ 0
    rw [mix i,sub_zero] at q
    linarith only [q,le₁]
  have cross:|-(∑i:Ix3,(G⁻¹) i.succ 0*p i)|≤3*‖p‖:=by
    rw [abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i:Ix3,‖p‖:=Finset.sum_le_sum (fun i _=>by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (row i) (abs_nonneg _)).trans (by simpa using pk i))
      _=_:=by simp
  let a(i j:Ix3):ℝ:=((G⁻¹) i.succ j.succ-(M⁻¹) i.succ j.succ)*p i*p j
  have square(i j:Ix3):|a i j|≤δ*‖p‖^2:=by
    rw [show a i j=_ from rfl,abs_mul,abs_mul,pow_two]
    have s:=mul_le_mul (h i.succ j.succ).le (pk i) (abs_nonneg _) dto.le
    have z:=mul_le_mul s (pk j) (abs_nonneg _) (mul_nonneg dto.le (norm_nonneg _))
    exact z.trans_eq (mul_assoc _ _ _)
  have Q:(∑i:Ix3,∑j:Ix3,(M⁻¹) i.succ j.succ*p i*p j)=μ*‖p‖^2:=by
    simp only [ms,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Real.norm_eq_abs,sq_abs,pow_two,mul_assoc]
  have eq:(∑i:Ix3,∑j:Ix3,(G⁻¹) i.succ j.succ*p i*p j)=μ*‖p‖^2+∑i:Ix3,∑j:Ix3,a i j:=by
    rw [←Q,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold a
    ring
  have B:(∑i:Ix3,∑j:Ix3, -δ*‖p‖^2)≤∑i:Ix3,∑j:Ix3,a i j:=by
    refine Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>?_))
    have m:-(δ*‖p‖^2)≤a i j:=(abs_le.mp (square i j)).1
    simpa only [neg_mul] using m
  have bb: -(9*δ)*‖p‖^2≤∑i:Ix3,∑j:Ix3,a i j:=by
    calc
      _=(∑i:Ix3,∑j:Ix3, -δ*‖p‖^2):=by simp;ring
      _≤_:=B
  have small:9*δ*‖p‖^2≤(c/2)*‖p‖^2:=
    mul_le_mul_of_nonneg_right (by linarith only [leC]) (sq_nonneg _)
  have cm':c*‖p‖^2≤μ*‖p‖^2:=mul_le_mul_of_nonneg_right cm (sq_nonneg _)
  refine ⟨dn,md₁,md₂,tn,ta,tb,cross,?_⟩
  rw [eq]
  linarith only [bb,small,cm']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_uniform_floors_of_the_true_outer_flat_model_family_pay_the_same_actual_cartesian_flux_prices_after_nonlinear_cutoff
