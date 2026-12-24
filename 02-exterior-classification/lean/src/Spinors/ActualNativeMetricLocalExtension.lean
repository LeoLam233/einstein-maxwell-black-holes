import integration_tod3.SpinActualNativeGammaSmooth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localize an actual positive spatial metric into a smooth positive
one on the native Euclidean chart, using a true compact bump and
the identity only outside the inspected physical germ. The chosen
metric is exactly the original h throughout an explicit open ball. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_identity_quadratic_pos (v : Tangent) (hv : v≠0) :
    0<spinPhysicalQuadratic (1:SpinRealMatrix) v := by
  have E : spinPhysicalQuadratic (1:SpinRealMatrix) v=∑ i,(v i)^2 := by
    unfold spinPhysicalQuadratic
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ i)]
    ring
  rw [E]
  obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
    by_contra! e
    apply hv
    exact funext e
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f:=fun k=>(v k)^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i))

theorem actual_spin_affine_quadratic (h : SpinRealMatrix) (η : ℝ) (v : Tangent) :
    spinPhysicalQuadratic (η • h+(1-η) • (1:SpinRealMatrix)) v=
      η*spinPhysicalQuadratic h v+(1-η)*spinPhysicalQuadratic (1:SpinRealMatrix) v := by
  simp only [spinPhysicalQuadratic,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    add_mul,Finset.sum_add_distrib,mul_assoc]

theorem actual_native_spin_metric_physical_local_extension
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) :
    ∃ (U : Set SpaceModel) (g : SpatialCov2),IsOpen U ∧ x∈U ∧ U⊆Ω ∧ EqOn g h U ∧
      (∀ i j,ContDiff ℝ ∞ (fun y=>g y i j)) ∧
      (∀ y i j,g y i j=g y j i) ∧
      ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (g y) v := by
  obtain ⟨r,hr,rb⟩ := Metric.isOpen_iff.mp O x hx
  let η : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let U := Metric.ball x (r/4)
  let K := Metric.closedBall x (r/2)
  let g : SpatialCov2 := fun y=>η y • h y+(1-η y) • (1:SpinRealMatrix)
  have KΩ : K⊆Ω := (Metric.closedBall_subset_ball (by linarith)).trans rb
  have Ks : tsupport (η : SpaceModel→ℝ)=K := by rw [η.tsupport_eq]
  have off (y : SpaceModel) (hy : y∉K) : η y=0 :=
    image_eq_zero_of_notMem_tsupport (f:=(η:SpaceModel→ℝ)) (x:=y) (fun h=>hy (Ks ▸ h))
  refine ⟨U,g,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans rb,?_ ,?_ ,?_ ,?_⟩
  · intro y hy
    have e := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    change η y • h y+(1-η y) • (1:SpinRealMatrix)=h y
    rw [e,one_smul,sub_self,zero_smul,add_zero]
  · intro i j
    have t : ContDiff ℝ ∞ (fun y=>η y*h y i j) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      by_cases hy : y∈Ω
      · exact (η.contDiff.contDiffAt).mul ((H i j).contDiffAt (O.mem_nhds hy))
      · have hyK : y∉K := fun a=>hy (KΩ a)
        have W : ∀ᶠ z in 𝓝 y,z∉K := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyK
        have e : (fun z=>η z*h z i j)=ᶠ[𝓝 y] fun _=>0 :=
          W.mono (fun z hz=>by
            change η z*h z i j=0
            rw [off z hz,zero_mul])
        exact contDiffAt_const.congr_of_eventuallyEq e
    exact t.add ((contDiff_const.sub η.contDiff).mul contDiff_const)
  · intro y i j
    by_cases hy : y∈Ω
    · simp only [g,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sym y hy i j,Matrix.one_apply,eq_comm]
    · have e := off y (fun k=>hy (KΩ k))
      simp [g,e,Matrix.one_apply,eq_comm]
  · intro y v hv
    by_cases hy : y∈Ω
    · have a : 0≤η y := η.nonneg
      have b : η y≤1 := η.le_one
      change 0<spinPhysicalQuadratic (η y • h y+(1-η y) • (1:SpinRealMatrix)) v
      rw [actual_spin_affine_quadratic]
      by_cases p : 0<η y
      · exact add_pos_of_pos_of_nonneg (mul_pos p (pos y hy v hv))
          (mul_nonneg (sub_nonneg.mpr b) (actual_spin_identity_quadratic_pos v hv).le)
      · rw [le_antisymm (le_of_not_gt p) a,zero_mul,sub_zero,one_mul,zero_add]
        exact actual_spin_identity_quadratic_pos v hv
    · have e := off y (fun k=>hy (KΩ k))
      simpa [g,e] using actual_spin_identity_quadratic_pos v hv

#print axioms actual_spin_identity_quadratic_pos
#print axioms actual_native_spin_metric_physical_local_extension
end
end EMClassification.Tod3.SpinClifford
