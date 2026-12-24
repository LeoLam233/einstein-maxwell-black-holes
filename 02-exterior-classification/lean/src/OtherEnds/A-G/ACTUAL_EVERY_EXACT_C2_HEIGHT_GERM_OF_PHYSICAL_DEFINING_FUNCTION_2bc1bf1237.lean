import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_HEIGHT_SLAB_GERM
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
theorem every_actual_C2_slice_height_germ_has_its_genuine_graph_differential_in_the_kernel_of_each_exact_same_slice_defining_scalar
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A:Set (E×ℝ)) (p:E×ℝ) (hp:p∈A) (R:HorizonActualSliceHeightGerm A p)
    (ρ:E×ℝ→ℝ) (hρ:DifferentiableAt ℝ ρ p) (hSame:∀ᶠ w in 𝓝 p,w∈A → ρ w=0):
    ∀ v:E,fderiv ℝ ρ p (v,fderiv ℝ R.h p.1 v)=0:=by
  let F:=fun x:E=>(x,R.h x)
  have h0:p.2=R.h p.1:=(R.read p.1 R.mem_U p.2 R.mem_J).mp hp
  have f0:F p.1=p:=Prod.ext rfl h0.symm
  have hc:ContDiffAt ℝ 2 R.h p.1:=(R.hC p.1 R.mem_U).contDiffAt (R.open_U.mem_nhds R.mem_U)
  have hd:DifferentiableAt ℝ R.h p.1:=hc.differentiableAt (by decide)
  let L: E→L[ℝ](E×ℝ):=(ContinuousLinearMap.id ℝ E).prod (fderiv ℝ R.h p.1)
  have hF:HasFDerivAt F L p.1:=(hasFDerivAt_id p.1).prodMk hd.hasFDerivAt
  have hNear:Tendsto F (𝓝 p.1) (𝓝 p):=f0 ▸ hF.continuousAt.tendsto
  have hJ:R.h p.1∈R.J:=h0 ▸ R.mem_J
  have zero:ρ ∘ F=ᶠ[𝓝 p.1](fun _:E=>(0:ℝ)):=by
    filter_upwards [hNear.eventually hSame,R.open_U.mem_nhds R.mem_U,
      hc.continuousAt.preimage_mem_nhds (R.open_J.mem_nhds hJ)] with x hq hx hj
    exact hq ((R.read x hx (R.h x) hj).mpr rfl)
  have hr:HasFDerivAt ρ (fderiv ℝ ρ p) (F p.1):=f0.symm ▸ hρ.hasFDerivAt
  have eq:=(hr.comp p.1 hF).unique ((hasFDerivAt_const (0:ℝ) p.1).congr_of_eventuallyEq zero)
  intro v
  exact DFunLike.congr_fun eq v
end
end EMClassification
#print axioms EMClassification.every_actual_C2_slice_height_germ_has_its_genuine_graph_differential_in_the_kernel_of_each_exact_same_slice_defining_scalar
