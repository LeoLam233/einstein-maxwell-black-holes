import C30RTod5TheSameReciprocalFermiCenterHasTheTrueCompletedScreenAndItsOriginalPhysicalPositiveInverse
open Set Filter Function Matrix TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]


def originalSeparatedFourRead : E→L[ℝ]C30RTod5BalancedNormalCoord:=
 (axisRead 0).prod ((axisRead 1).prod ((axisRead 2).prod (axisRead 3)))

private theorem org_inj : Injective originalSeparatedFourRead:=by
 intro x y h
 apply PiLp.ext; intro j; fin_cases j
 · exact congrArg (fun p:C30RTod5BalancedNormalCoord=>p.1) h
 · exact congrArg (fun p:C30RTod5BalancedNormalCoord=>p.2.1) h
 · exact congrArg (fun p:C30RTod5BalancedNormalCoord=>p.2.2.1) h
 · exact congrArg (fun p:C30RTod5BalancedNormalCoord=>p.2.2.2) h

theorem the_same_actual_reciprocal_fermi_change_has_full_rank_and_the_two_exact_signed_normal_rows_in_its_original_four_physical_components
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
 (D:ActualNativeGaussianFermiWriter H J κ T i)(s:Bool)(a:Y→ℝ)(V:Set Y)(vo:IsOpen V)
 (hs:ContDiffOn ℝ ∞ a V)(hp:∀y∈V,0<a y)(y₀:Y)(live:y₀∈V)
 (same:nativeArmOriginalCenter i=c30rTod5LiftArmScreen y₀):
 let x:=nativeArmOriginalCenter i
 let Z:=c30rTod5ReciprocalFermiCoordinate s a ∘ originalSeparatedFourRead
 let U: Set E:=(fun q:E=>(q 2,q 3)) ⁻¹' V
 IsOpen U ∧ x∈U ∧ ContDiffOn ℝ ∞ Z U ∧ (∀z∈U,Injective (fderiv ℝ Z z)) ∧
 Z x=x ∧ (∀z∈U,0<z 0→0<z 1→0<Z z 0∧0<Z z 1) ∧
 ∀u v:E, chartB D.G x (fderiv ℝ Z x u) (fderiv ℝ Z x v)=
    (u 0*v 1+u 1*v 0)/2+chartB D.G x (c30rTod5LiftArmScreen (u 2,u 3)) (c30rTod5LiftArmScreen (v 2,v 3)):=by
 classical
 intro x Z U
 let L:=originalSeparatedFourRead
 let Z':=c30rTod5ReciprocalFermiCoordinate s a
 let p:C30RTod5BalancedNormalCoord:=(0,(0,y₀))
 have lp:L x=p:=by
  change originalSeparatedFourRead (nativeArmOriginalCenter i)=_
  rw [same];ext <;> simp [originalSeparatedFourRead,c30rTod5LiftArmScreen,axisRead,eAxis,p]
 let q:E→Y:=fun z=>(z 2,z 3)
 have cq:Continuous q:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
 have uo:IsOpen U:=vo.preimage cq
 have xu:x∈U:=by
   change (L x).2.2∈V
   rw [lp];exact live
 obtain ⟨sm,rows⟩:=c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge s a V vo hs hp
 have cs:ContDiffOn ℝ ∞ Z U:=sm.comp L.contDiff.contDiffOn (fun _ h=>h)
 have openP:IsOpen ((fun z:C30RTod5BalancedNormalCoord=>z.2.2) ⁻¹' V):=vo.preimage (continuous_snd.comp continuous_snd)
 have jd (z:E)(hz:z∈U):fderiv ℝ Z z=(fderiv ℝ Z' (L z)).comp L:=by
   change fderiv ℝ (Z' ∘ L) z=_
   rw [fderiv_comp z ((sm.contDiffAt (openP.mem_nhds hz)).differentiableAt (by simp)) L.differentiableAt,L.fderiv]
 have dd:=c30rTod5_the_reciprocal_native_arm_gauge_differentiates_to_the_exact_two_normal_scales_and_unchanged_angle_at_the_vertex s a y₀ (hs.contDiffAt (vo.mem_nhds live)) (hp _ live)
 refine ⟨uo,xu,cs,?_,?_,?_,?_⟩
 · intro z hz
   rw [jd z hz]
   exact (c30rTod5_the_true_reciprocal_material_normal_gauge_keeps_full_coordinate_rank_everywhere_in_its_native_angle_room s a V vo hs hp (L z) hz).comp org_inj
 · change Z' (L x)=x;rw [lp];exact dd.1.trans same.symm
 · intro z hz A B
   obtain ⟨a₀,a₁,_⟩:=rows (L z)
   change 0<Z' (L z) 0 ∧ 0<Z' (L z) 1
   rw [a₀,a₁]
   have u:=mul_pos A (hp (q z) hz)
   have v:=mul_pos B (inv_pos.mpr (hp (q z) hz))
   cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact ⟨by assumption,by assumption⟩
 · intro u v
   have dr(j:E):let d:=fderiv ℝ Z x j
      d 0=(if s then j 0*a y₀ else j 1*(a y₀)⁻¹) ∧
      d 1=(if s then j 1*(a y₀)⁻¹ else j 0*a y₀) ∧ (d 2,d 3)=(j 2,j 3):=by
    intro d
    dsimp only [d];rw [jd x xu,ContinuousLinearMap.comp_apply,lp]
    change fderiv ℝ (c30rTod5ReciprocalFermiCoordinate s a) p (L j) 0=_ ∧ _
    rw [dd.2 (L j)]
    cases s <;> simp [L,originalSeparatedFourRead,c30rTod5OrientedArmAxis,c30rTod5LiftArmScreen,axisRead,eAxis]
   obtain ⟨spos,split⟩:=c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i D
   obtain ⟨aU,bU,cU⟩:=dr u
   obtain ⟨aV,bV,cV⟩:=dr v
   have e:=split (fderiv ℝ Z x u) (fderiv ℝ Z x v)
   rw [aU,bU,aV,bV,cU,cV] at e
   change _=(u 0*v 1+u 1*v 0)/2+_ 
   rw [e]
   congr 1
   have az:a y₀≠0:=(hp _ live).ne'
   cases s <;>simp only [Bool.false_eq_true,if_false,if_true] <;>field_simp [az] <;>ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_reciprocal_fermi_change_has_full_rank_and_the_two_exact_signed_normal_rows_in_its_original_four_physical_components
