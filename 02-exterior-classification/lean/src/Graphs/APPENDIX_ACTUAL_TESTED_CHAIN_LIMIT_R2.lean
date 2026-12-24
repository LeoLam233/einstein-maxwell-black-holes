import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_L2_TEST_PAIRING_LIMIT_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_TEST_AE_READ

/-! Transfer the exact smooth tested identity with the original
graph flux onto its true weak Hessian. Every tested integral is
taken with the same volume in the same chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_integrate_smooth_flux_on_test
    (Ω : Opens SpaceModel) (e : SpaceModel) (q φ : SpaceModel→ℝ)
    (p : SmoothLocalTest Ω φ) (s : ContDiffOn ℝ 1 q Ω) :
    (∫ x,φ x*chartDirectional e q x)+(∫ x,chartDirectional e φ x*q x)=0 := by
  let f := fun x=>φ x*q x
  have cs : tsupport f⊆tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra h
    exact hx (by unfold f; rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
  have ks : HasCompactSupport f := p.2.1.of_isClosed_subset (isClosed_tsupport f) cs
  have ds : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈Ω
    · exact ((p.1.of_le (show (1:WithTop ENat)≤∞ by simp)).contDiffAt.mul (s.contDiffAt (Ω.isOpen.mem_nhds hx)))
    · have ht : x∉tsupport f := fun h=>hx (p.2.2 (cs h))
      have z : f =ᶠ[𝓝 x] fun _=>(0:ℝ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ht] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : SpaceModel=>(0:ℝ)) x).congr_of_eventuallyEq z
  have der (x : SpaceModel) :
      fderiv ℝ f x e=chartDirectional e φ x*q x+φ x*chartDirectional e q x := by
    by_cases hx : x∈Ω
    · have dφ := p.1.differentiable (by simp) x
      have dq := (s.differentiableOn (by simp) x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
      rw [show f=φ*q by rfl, fderiv_mul dφ dq]
      simp only [add_apply,smul_apply,smul_eq_mul,chartDirectional]
      ring
    · have hn : x∉tsupport φ := fun h=>hx (p.2.2 h)
      have hn' : x∉tsupport f := fun h=>hn (cs h)
      rw [fderiv_of_notMem_tsupport ℝ hn',chartDirectional,fderiv_of_notMem_tsupport ℝ hn,
        image_eq_zero_of_notMem_tsupport hn]
      simp
  have A : Integrable (fun x=>chartDirectional e φ x*q x) volume :=
    (p.directional e).integrable_mul (s.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have I : Integrable (fun x=>fderiv ℝ f x e) volume :=
    ((ds.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      (ks.fderiv_apply ℝ e)
  have B : Integrable (fun x=>φ x*chartDirectional e q x) volume := by
    refine (I.sub A).congr (Eventually.of_forall (fun x=>?_))
    change fderiv ℝ f x e-chartDirectional e φ x*q x=_
    rw [der]
    ring
  rw [←integral_add B A]
  have E : (fun x=>φ x*chartDirectional e q x+chartDirectional e φ x*q x)=fun x=>fderiv ℝ f x e :=
    funext (fun x=>by rw [der,add_comm])
  rw [E]
  exact actual_native_compact_directional_integral_zero f ds ks e

theorem actualGraph_same_tested_balance_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : X→ℝ) (dφ : Ix3→X→ℝ)
    (flux : ℕ→Ix3→X→ℝ) (F : Ix3→X→ℝ)
    (div : ℕ→X→ℝ) (D : X→ℝ)
    (p : MemLp φ 2 μ) (dp : ∀ i,MemLp (dφ i) 2 μ)
    (fi : ∀ n i,MemLp (flux n i) 2 μ) (Fi : ∀ i,MemLp (F i) 2 μ)
    (di : ∀ n,MemLp (div n) 2 μ) (Di : MemLp D 2 μ)
    (fl : ∀ i,Tendsto (fun n=>∫ x,(flux n i x-F i x)^2 ∂μ) atTop (𝓝 0))
    (dl : Tendsto (fun n=>∫ x,(div n x-D x)^2 ∂μ) atTop (𝓝 0))
    (id : ∀ n,(∫ x,φ x*div n x ∂μ)+
      ((∫ x,dφ 0 x*flux n 0 x ∂μ)+(∫ x,dφ 1 x*flux n 1 x ∂μ)+
      (∫ x,dφ 2 x*flux n 2 x ∂μ))=0) :
    (∫ x,φ x*D x ∂μ)+((∫ x,dφ 0 x*F 0 x ∂μ)+(∫ x,dφ 1 x*F 1 x ∂μ)+
      (∫ x,dφ 2 x*F 2 x ∂μ))=0 := by
  have T i := actualGraph_strongL2_pairing_limit (fun n=>flux n i) (F i) (dφ i)
    (fun n=>fi n i) (Fi i) (dp i) (fl i)
  have U := actualGraph_strongL2_pairing_limit div D φ di Di p dl
  have L := U.add (((T 0).add (T 1)).add (T 2))
  apply tendsto_nhds_unique L
  simpa only [id] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_integrate_smooth_flux_on_test
#print axioms EMClassification.Tod4.actualGraph_same_tested_balance_limit
