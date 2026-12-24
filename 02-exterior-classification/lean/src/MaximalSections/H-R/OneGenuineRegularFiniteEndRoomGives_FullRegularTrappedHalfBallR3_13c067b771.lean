import C30RTod5TheSamePositiveRegularFiniteMeridianKeepsItsOriginalUncutSectionEventThroughItsActualPhysicalRadiusInverseR2

import C30RTod5TheActualSmoothFiniteRimsInTheirOwnCorotatingAnglePayOneEntireOldJacobiLapseTraceR2

namespace EMClassification.Tod4
open Set Metric TopologicalSpace Function C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "A" => (ℝ×ℝ)

/-- A uniform boost-height bound fits every sufficiently small true
hyperbolic meridian over a smaller real angular open room inside its
actual regular signed spacetime receiver. -/
theorem c30rTod5_one_actual_regular_spacetime_open_at_its_finite_angular_axis_contains_all_small_original_hyperbolic_meridians_at_bounded_boost
    (W:Set E)(Wo:IsOpen W)(O:Set A)(Oo:IsOpen O)(y:A)(yo:y∈O)
    (atW:c30rTod5CanonicalTravelSlots.symm (0,0,y)∈W)(d B:ℝ)(dp:0<d):
    ∃U:Set A,IsOpen U ∧ y∈U ∧ U⊆O ∧ ∃δ>0,δ<d ∧
    ∀r∈Ioo (0:ℝ) δ,∀v∈U,∀t:ℝ,|t|≤B→
      c30rTod5CanonicalTravelSlots.symm (r*Real.sinh t,r*Real.cosh t,v)∈W:=by
  let C:=c30rTod5CanonicalTravelSlots
  have zin:(0,0,y)∈C.symm ⁻¹' W:=atW
  obtain ⟨a,ap,ar⟩:=Metric.mem_nhds_iff.mp ((Wo.preimage C.symm.continuous).mem_nhds zin)
  let δ:=min (d/2) (a/(2*Real.exp B))
  have δp:0<δ:=lt_min (half_pos dp) (div_pos ap (mul_pos (by norm_num) (Real.exp_pos _)))
  refine ⟨ball y a∩O,isOpen_ball.inter Oo,⟨mem_ball_self ap,yo⟩,inter_subset_right,δ,δp,
    (min_le_left _ _).trans_lt (half_lt_self dp),?_⟩
  intro r hr v hv t ht
  have tr: t≤B:=(le_abs_self t).trans ht
  have tl:-t≤B:=(neg_le_abs t).trans ht
  have ep:=Real.exp_le_exp.mpr tr
  have em:=Real.exp_le_exp.mpr tl
  have cc:Real.cosh t≤Real.exp B:=by rw [Real.cosh_eq];linarith only [ep,em]
  have sh:|Real.sinh t|≤Real.exp B:=by
    rw [abs_le,Real.sinh_eq]
    have p:=Real.exp_pos t
    have m:=Real.exp_pos (-t)
    constructor <;> linarith only [p,m,ep,em]
  have rd:r<a/(2*Real.exp B):=hr.2.trans_le (min_le_right _ _)
  have pa:0<2*Real.exp B:=mul_pos (by norm_num) (Real.exp_pos _)
  have rm:= (lt_div_iff₀ pa).mp rd
  have f:r*Real.exp B<a:=by
    nlinarith only [rm,ap]
  apply ar
  change dist (r*Real.sinh t,r*Real.cosh t,v) (0,0,y)<a
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
  exact ⟨(by rw [abs_mul,abs_of_pos hr.1];exact (mul_le_mul_of_nonneg_left sh hr.1.le).trans_lt f),
     (by rw [abs_of_pos (mul_pos hr.1 (Real.cosh_pos _))];exact (mul_le_mul_of_nonneg_left cc hr.1.le).trans_lt f),
     (by simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using mem_ball.mp hv.1)⟩

/-- All points of the same trapped regular height in a fixed small
positive spatial ball lie in the chosen original positive radial
product and its signed spacetime room. This choice is independent
of the derivative or a seam value of the height. -/
theorem c30rTod5_the_true_regular_finite_ball_lies_in_its_own_angular_product_and_full_signed_receiver_for_every_subnull_trapped_height
    (W:Set E)(Wo:IsOpen W)(O:Set A)(Oo:IsOpen O)(y:A)(yo:y∈O)
    (atW:actualAxisRepack.symm (0,c30rTod5ActualFiniteAngularFoot y)∈W)
    (d₀ δ k:ℝ)(d₀p:0<d₀)(δp:0<δ)(k₁:k≤1):
    let z:=c30rTod5ActualFiniteAngularFoot y
    let R:=c30rTod5ActualRegularOldFiniteSpatialSlots
    ∃d>0,d<d₀ ∧ ∀x∈ball z d,0<x 0→
      R x∈Ioo (0:ℝ) (δ/2)×ˢO ∧ ∀b:ℝ,|b|≤k*x 0→actualAxisRepack.symm (b,x)∈W:=by
  intro z R
  have zr:R z=(0,y):=by
    ext <;> simp [R,z,c30rTod5ActualRegularOldFiniteSpatialSlots,c30rTod5ActualFiniteAngularFoot,endUnitAxis]
  have z0:z 0=0:=congrArg Prod.fst zr
  have zo:z∈(Prod.snd∘R) ⁻¹' O:=by change (R z).2∈O;rw [zr];exact yo
  obtain ⟨b,bp,B⟩:=Metric.mem_nhds_iff.mp (((Oo.preimage (continuous_snd.comp R.continuous))).mem_nhds zo)
  obtain ⟨a,ap,place⟩:=Metric.mem_nhds_iff.mp ((Wo.preimage actualAxisRepack.symm.continuous).mem_nhds atW)
  let d:=min (d₀/2) (min (δ/2) (min a b))
  have dp:0<d:=lt_min (half_pos d₀p) (lt_min (half_pos δp) (lt_min ap bp))
  refine ⟨d,dp,(min_le_left _ _).trans_lt (half_lt_self d₀p),?_⟩
  intro x hx xp
  have e:=mem_ball.mp hx
  have core:x 0≤dist x z:=by
    rw [dist_eq_norm]
    simpa only [PiLp.sub_apply,z0,sub_zero,Real.norm_eq_abs,abs_of_pos xp] using PiLp.norm_apply_le (x-z) (0:Ix3)
  have zδ:x 0<δ/2:=(core.trans_lt e).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have za:dist x z<a:=e.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have zb:dist x z<b:=e.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨⟨xp,zδ⟩,B (mem_ball.mpr zb)⟩,?_⟩
  intro h ht
  have hh:|h|<a:=(ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right k₁ xp.le)).trans_lt (core.trans_lt za)
  apply place
  change dist (h,x) (0,z)<a
  simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro hh za

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_regular_spacetime_open_at_its_finite_angular_axis_contains_all_small_original_hyperbolic_meridians_at_bounded_boost
#print axioms EMClassification.Tod4.c30rTod5_the_true_regular_finite_ball_lies_in_its_own_angular_product_and_full_signed_receiver_for_every_subnull_trapped_height
