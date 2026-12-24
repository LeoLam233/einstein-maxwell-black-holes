import C30RTod5TheSameSelectedOrdinaryPositiveGravityPhysicalEndPaysEveryActualCentralOldRegularSlopeInputFromItsOwnNormalizedGraphR2

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "P" => (ℝ×A)
local notation "I₂" => 𝓘(ℝ,A)
local notation "I₃" => 𝓘(ℝ,P)

theorem c30rTod5_the_actual_finite_center_foot_belongs_to_one_true_open_angular_neighborhood_inside_the_same_compact_material_cover
    {C:Type*}[TopologicalSpace C](a:OpenPartialHomeomorph C A)(O:Set C)(Oo:IsOpen O)
    (i:C)(io:i∈O)(aO:O⊆a.source)(K:Set E)
    (feet:∀y∈O,c30rTod5LiftArmScreen (a y)∈K)(r:ℝ)(rp:0<r):
    ∃V:Set A,IsOpen V ∧ a i∈V ∧ V⊆a.target ∧
      V⊆((fun z:E=>(z 2,z 3)) '' K)∩closedBall (a i) r:=by
  have it:a i∈a.target:=a.map_source (aO io)
  have inok:a.symm (a i)∈O:=(a.left_inv (aO io)).symm ▸ io
  have H₀:∀ᶠ x in 𝓝 (a i),a.symm x∈O:=(a.symm.continuousAt it).eventually (Oo.mem_nhds inok)
  obtain ⟨d,dp,sub⟩:=Metric.mem_nhds_iff.mp (H₀.and (a.open_target.eventually_mem it))
  let V:=ball (a i) (min d r)
  have toD:V⊆ball (a i) d:=ball_subset_ball (min_le_left _ _)
  refine ⟨V,isOpen_ball,mem_ball_self (lt_min dp rp),fun y hy=>(sub (toD hy)).2,?_⟩
  intro y hy
  have f:=sub (toD hy)
  have toR:V⊆closedBall (a i) r:=ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
  refine ⟨⟨c30rTod5LiftArmScreen (a (a.symm y)),feet _ f.1,?_⟩,toR hy⟩
  rw [a.right_inv f.2]
  ext <;> simp [c30rTod5LiftArmScreen,eAxis]

theorem c30rTod5_the_original_measured_corotating_height_is_smooth_in_the_actual_positive_radius_and_angular_writer
    {C:Type*}[TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C]
    (a:OpenPartialHomeomorph C A)(O:Set A)(Oo:IsOpen O)(aO:O⊆a.target)
    (h:ℝ×C→ℝ)(l d β:ℝ)(dl:d≤Real.exp (-l))
    (as:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (hs:ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi l×ˢuniv)):
    ContDiffOn ℝ ∞ (fun p:P=>β*h (-Real.log p.1,a.symm p.2)) (Ioo (0:ℝ) d×ˢO):=by
  intro p hp
  have rp:0<p.1:=hp.1.1
  have rt:p.2∈a.target:=aO hp.2
  have late:l< -Real.log p.1:=by
    have f:=Real.log_lt_log rp (hp.1.2.trans_le dl)
    rw [Real.log_exp] at f
    linarith
  have lr:ContDiffAt ℝ ∞ (fun p:P=> -Real.log p.1) p:=
    ((Real.contDiffAt_log.mpr rp.ne').comp p contDiffAt_fst).neg
  have av:ContMDiffAt I₃ I₂ ∞ (a.symm∘Prod.snd) p:=
    (as.contMDiffAt (a.open_target.mem_nhds rt)).comp p
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  let F:=fun p:P=>(-Real.log p.1,a.symm p.2)
  have fS:ContMDiffAt I₃ (RModel.prod I₂) ∞ F p:=
    (contMDiffAt_iff_contDiffAt.mpr lr).prodMk av
  have hS:ContMDiffAt (RModel.prod I₂) RModel ∞ h (F p):=
    hs.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨late,mem_univ _⟩)
  exact (contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.mp (hS.comp p fS))).contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_center_foot_belongs_to_one_true_open_angular_neighborhood_inside_the_same_compact_material_cover
#print axioms EMClassification.Tod4.c30rTod5_the_original_measured_corotating_height_is_smooth_in_the_actual_positive_radius_and_angular_writer
