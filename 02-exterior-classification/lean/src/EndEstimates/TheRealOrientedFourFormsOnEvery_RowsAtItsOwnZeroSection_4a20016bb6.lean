import C30RSeatSpin.OriginalPhysicalEachActualFiniteEndHasOneLiteralFiniteCoverOfItsOwnSignedInwardAngularRoomsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.C30RSeatFlux Tod3.Recovery Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinEnd Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open C30RSeatEnds
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V₃" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem c30rTod6_the_actual_original_four_rotated_and_corrected_form_slots_of_the_chosen_clock_are_alternating
    (N:RestActualOriginalPhysicalEndReceipt H τ)(θ:ℝ)(x:M)(i:Ix4)(v w:E):
    actualSameFinalOriginalFourPhysicalFormSlots H N θ x i v w=
      -actualSameFinalOriginalFourPhysicalFormSlots H N θ x i w v:=by
  let α:=N.a⁻¹
  let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr N.a0)
  let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr N.a0) H.R
  let o:=knActualOrientationOnIdenticalOriginalRegion reg N.orientation
  let a:=fun z=>α*N.electric z
  let b:=fun z=>α*N.magnetic z
  let F:=actualRecoveryUnrotateTensor H.F (actualOrientedDual N.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
  let C:=actualSameFinalOriginalFourPhysicalFormSlots H N θ x i
  have diag(u:E):C u u=0:=by
    fin_cases i
    · change Real.cos θ*H.F x u u+(-Real.sin θ)*actualOrientedDual N.orientation H.g H.F x u u=0
      rw [H.F_alt x u,actualOrientedDual_isAlternating N.orientation H.g H.F x u]
      ring
    · exact actualOrientedDual_isAlternating N.orientation H.g F x u
    · have ku:actualOriginalKillingTensor H' x u u=0:=
        Tod3.ChartCovariance.actual_originalKilling_alternating H' x u
      change actualOriginalKillingTensor H' x u u-2*(a x*H'.F x u u+b x*actualOrientedDual o H'.g H'.F x u u)=0
      rw [ku,H'.F_alt x u,actualOrientedDual_isAlternating o H'.g H'.F x u]
      ring
    · exact actualCorrectedTwistTwo_alternating H' o a b x u
  have sum:=diag (v+w)
  simp only [map_add,_root_.add_apply,diag] at sum
  change C v w= -C w v
  linarith only [sum]

/-- The actually registered angular writer may have forgotten an arbitrary
extension of Faraday away from its positive half. Its measured four fields
nevertheless have the reversed physical rows at every point reached by
that half, in particular on the complete zero angular plate. -/
theorem c30rTod6_the_same_registered_finite_fields_keep_their_reversed_physical_rows_from_their_actual_positive_side_up_to_each_zero_angular_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)
    (w:C30RBase H→ℝ)(ch:ChartedSpace Ω Y)(reg:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(c:ℝ)(y:Y)
    (R:C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w ch reg c y):
    let J:=actualStationaryGraphWrittenInclusion R.roof
    let P:=R.spatial ∩ J ⁻¹' R.positiveWedge
    let C:=fun z i=>actualFiniteSignedPhaseAndADMCorrectedInputs (fun k=>R.rawForms k (J z)) N.a⁻¹ θ (R.electric (J z)) (R.magnetic (J z)) i
    (∀x∈R.spatial, x∈closure P → ∀i v n,C x i v n= -C x i n v) ∧
    ∀a∈(R.angle:Set Ω),let x:=c30rTod6ActualRegularAngularPoint (0,a)
      x∈R.spatial ∧ x∈closure P ∧ ∀i v n,C x i v n= -C x i n v:=by
  intro J P C
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,Wo,_,hs,into,_,_,es,bs,_,fs,_,_,_,_,_,physical,_,flight⟩:=R.actual
  have Js:ContDiffOn ℝ ∞ J R.spatial:=by
    change ContDiffOn ℝ ∞ (fun z=>actualAxisRepack.symm (R.roof z,z)) R.spatial
    exact actualAxisRepack.symm.contDiff.comp_contDiffOn (hs.prodMk contDiffOn_id)
  letI : NormedSpace ℝ ChartBilinear :=
    inferInstanceAs (NormedSpace ℝ (E→L[ℝ](E→L[ℝ]ℝ)))
  have eff(i:Ix4)(v n:E):ContinuousOn (fun z=>C z i v n) R.spatial:=by
    have first(k:Ix4):ContinuousOn (fun z=>R.rawForms k (J z) v n) R.spatial:=
      ((((fs k).comp Js into).clm_apply (contDiffOn_const (c:=v))).clm_apply (contDiffOn_const (c:=n))).continuousOn
    have ea:ContinuousOn (R.electric∘J) R.spatial:=(es.comp Js into).continuousOn
    have eb:ContinuousOn (R.magnetic∘J) R.spatial:=(bs.comp Js into).continuousOn
    have mult(c:ℝ){g:V₃→ℝ}(hg:ContinuousOn g R.spatial):ContinuousOn (fun z=>c*g z) R.spatial:=
      (continuousOn_const (c:=c)).mul hg
    fin_cases i
    · exact (mult (Real.cos θ) (first 0)).add (mult (-Real.sin θ) (first 1))
    · exact (mult (Real.sin θ) (first 0)).add (mult (Real.cos θ) (first 1))
    · exact mult N.a⁻¹ ((first 2).sub (mult 2 ((ea.mul (first 0)).add (eb.mul (first 1)))))
    · exact mult N.a⁻¹ ((first 3).sub (mult 2 ((ea.mul (first 1)).sub (eb.mul (first 0)))))
  have closed(x:V₃)(hx:x∈R.spatial)(xp:x∈closure P)(i:Ix4)(v n:E):C x i v n= -C x i n v:=by
    haveI : NeBot (𝓝[P] x) := mem_closure_iff_nhdsWithin_neBot.mp xp
    have read(v n:E):ContinuousOn (fun z=>C z i v n) R.spatial:=
      eff i v n
    have ps:P⊆R.spatial:=inter_subset_left
    have left:=((read v n) x hx).mono ps
    have right:=(((read n v).neg) x hx).mono ps
    have eq:(fun z=>C z i v n)=ᶠ[𝓝[P] x](fun z=> -C z i n v):=by
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨_,_,row⟩:=physical z hz
      rw [row i v n,row i n v]
      exact c30rTod6_the_actual_original_four_rotated_and_corrected_form_slots_of_the_chosen_clock_are_alternating N θ _ i _ _
    exact tendsto_nhds_unique_of_eventuallyEq left right eq
  refine ⟨closed,?_⟩
  intro a ha x
  let f:=fun r:ℝ=>c30rTod6ActualRegularAngularPoint (r,a)
  have fc:Continuous f:=by
    dsimp [f,c30rTod6ActualRegularAngularPoint]
    fun_prop
  have par:(0:ℝ)∈Ioo (-R.radius) R.radius:=⟨neg_lt_zero.mpr R.positiveRadius,R.positiveRadius⟩
  have here:x∈R.spatial:=(flight (0,a) ⟨par,ha⟩).1
  have path:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x):=fc.continuousAt.continuousWithinAt.tendsto
  have visit:∀ᶠr in 𝓝[>] (0:ℝ),f r∈P:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds R.positiveRadius)] with r lower upper
    have rp:0<r:=lower
    have lot:=(flight (r,a) ⟨⟨par.1.trans rp,upper⟩,ha⟩)
    exact ⟨lot.1,(lot.2 rp).2.1⟩
  have xp:x∈closure P:=mem_closure_of_tendsto path visit
  exact ⟨here,xp,closed x here xp⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_original_four_rotated_and_corrected_form_slots_of_the_chosen_clock_are_alternating
#print axioms EMClassification.Tod4.c30rTod6_the_same_registered_finite_fields_keep_their_reversed_physical_rows_from_their_actual_positive_side_up_to_each_zero_angular_mark
