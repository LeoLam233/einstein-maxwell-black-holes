import TOD4_SCHAUDER_ACTUAL_AFFINE_WEAK_PULL_R2

/-! A regular cut-and-rescaled graph is returned to the same
original physical graph. The actual inverse affine map fixes
the normalized center and no representative is changed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_original_regular_from_affine_germ
    (z : SpaceModel) (L : SpaceModel≃L[ℝ]SpaceModel)
    (u W : SpaceModel→ℝ) (k : WithTop ENat)
    (WC : ContDiff ℝ k W)
    (eq : W=ᶠ[𝓝 (0:SpaceModel)] u ∘ actualGraphSchauderAffine z L) :
    ContDiffAt ℝ k u z := by
  let a := actualGraphSchauderAffine z L
  have az : a 0=z := by change z+L 0=z; rw [map_zero,add_zero]
  have aiz : a.symm z=0 := az ▸ a.symm_apply_apply 0
  have e (x : SpaceModel) : a.symm x=L.symm (x-z) := by
    change L.symm (-z+x)=L.symm (x-z)
    congr 1
    abel
  have E : (a.symm : SpaceModel→SpaceModel)=(fun x=>L.symm (x-z)) := funext e
  have c : ContDiff ℝ k (a.symm : SpaceModel→SpaceModel) := by
    rw [E]
    exact L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have h : W ∘ a.symm=ᶠ[𝓝 z] u := by
    have ta := (a.symm.continuous.continuousAt (x:=z)).tendsto
    rw [aiz] at ta
    filter_upwards [ta.eventually eq] with x hx
    change W (a.symm x)=u x
    exact hx.trans (congrArg u (a.apply_symm_apply x))
  exact (WC.comp c).contDiffAt.congr_of_eventuallyEq h.symm

theorem actualGraph_original_regular_from_real_cutoff
    (z : SpaceModel) (L : SpaceModel≃L[ℝ]SpaceModel)
    (u η : SpaceModel→ℝ) (k : WithTop ENat)
    (WC : ContDiff ℝ k (fun x=>η x*u (actualGraphSchauderAffine z L x)))
    (s : η=ᶠ[𝓝 (0:SpaceModel)] fun _=>(1:ℝ)) :
    ContDiffAt ℝ k u z := by
  exact actualGraph_original_regular_from_affine_germ z L u _ k WC
    (s.mono (fun x e=>by change η x*u (actualGraphSchauderAffine z L x)=_; rw [e,one_mul]; rfl))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_regular_from_affine_germ
#print axioms EMClassification.Tod4.actualGraph_original_regular_from_real_cutoff
