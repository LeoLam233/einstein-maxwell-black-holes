import TOD2_REALIZATION_KN_ACTUAL_UNIT_SPHERE_MANIFOLD_R2

/-! Each Cartesian entry of the same KN unit direction is smooth
in its actual signed six-chart atlas, also at both poles. -/
namespace EMClassification.KNConverse
open Set Filter Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_sphere_native_inverse_components_are_smooth
    (i k:Fin 3) (b:Bool) :
    let e:=knActualSphereHemisphereChart i b
    ContDiffOn ℝ ∞ (fun z=>(e.symm z).val k) e.target := by
  intro e
  rw [kn_actual_hemisphere_rotation_target_eq]
  let s : ℝ := if b then 1 else -1
  let Q := knActualCyclicPoleMove i
  let H := knOriginalOrientedSpherePoleValue s
  have hs : s=1∨s= -1 := by cases b <;> simp [s]
  have sh : s^2=1 := by rcases hs with E|E <;> rw [E] <;> norm_num
  have C (l:Fin 3) : ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>H z l) originalPoleDisk := by
    intro z hz
    have R : 0<1-z.1^2-(s*z.2)^2 := by
      change z.1^2+z.2^2<1 at hz
      rw [mul_pow,sh,one_mul]
      linarith only [hz]
    fin_cases l
    · exact contDiffAt_fst.contDiffWithinAt
    · exact (contDiffAt_const.mul contDiffAt_snd).contDiffWithinAt
    · change ContDiffWithinAt ℝ ∞ (fun w:ℝ×ℝ=>s*Real.sqrt (1-w.1^2-(s*w.2)^2))
        originalPoleDisk z
      exact (contDiffAt_const.mul (((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub
        ((contDiffAt_const.mul contDiffAt_snd).pow 2)).sqrt R.ne')).contDiffWithinAt
  apply (C (Q.symm k)).congr
  intro z hz
  change ((knOriginalOrientedHemisphere s hs).symm z).val (Q.symm k)=H z (Q.symm k)
  rw [kn_actual_oriented_hemisphere_symm_value s hs z hz]

theorem kn_actual_whole_sphere_original_native_components_are_smooth (i:Fin 3) :
    let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
    ContMDiff KNActualSphereModel RModel ∞ (fun n:KNUnitDirection=>n.val i) := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection:=knOriginalUnitSphereChartedSpace
  let _ : IsManifold KNActualSphereModel ∞ KNUnitDirection:=knOriginalUnitSphereIsManifold
  change ContMDiff KNActualSphereModel RModel ∞ (fun n:KNUnitDirection=>n.val i)
  intro n
  let e:=chartAt (ℝ×ℝ) n
  have ne : n∈e.source := mem_chart_source _ _
  have eT : e n∈e.target := e.map_source ne
  have M:e∈atlas (ℝ×ℝ) KNUnitDirection := chart_mem_atlas _ _
  change e∈range (fun q:Fin 3×Bool=>knActualSphereHemisphereChart q.1 q.2) at M
  obtain ⟨⟨a,b⟩,J⟩:=M
  have P : ContDiffOn ℝ ∞ (fun z=>(e.symm z).val i) e.target := by
    rw [←J]
    exact kn_actual_sphere_native_inverse_components_are_smooth a i b
  have H : ContMDiffAt KNActualSphereModel RModel ∞ (fun z=>(e.symm z).val i) (e n) :=
    (P.contDiffAt (e.open_target.mem_nhds eT)).contMDiffAt
  have A : ContMDiffAt KNActualSphereModel KNActualSphereModel ∞ e n :=
    (contMDiffOn_chart (I:=KNActualSphereModel) (x:=n)).contMDiffAt (e.open_source.mem_nhds ne)
  apply (H.comp n A).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ne] with x X
  change x.val i=(e.symm (e x)).val i
  rw [e.left_inv X]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_sphere_native_inverse_components_are_smooth
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_original_native_components_are_smooth
