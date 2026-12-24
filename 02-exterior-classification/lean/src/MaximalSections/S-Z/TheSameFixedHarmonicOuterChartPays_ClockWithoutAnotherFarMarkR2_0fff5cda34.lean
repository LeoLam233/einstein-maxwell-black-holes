import C30RTod5TheSameMatchedPhysicalTimeRetainsEveryTrueOriginalHarmonicCartesianDomainAndEveryInnerZeroEvent
import C30RTod5TheSameActualHarmonicFarProductSuppliesItsWholeOriginalStationaryClockAndMatchingApertureR4
import C30RTod5TheSameOriginalHarmonicADMEndKeepsItsLiteralCartesianWriterAndItsSmoothLogPolarCollarR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.Recovery Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The fixed harmonic spatial reader already present in the matched
old book gives its future clock aperture on any later true log rim.
The raw tail marking is recovered from the same physical ADM zero
event, not by taking another harmonic chart or another affine time. -/
theorem c30rTod5_the_same_old_ADM_harmonic_chart_pays_every_later_true_logarithmic_comparison_clock_on_its_own_matched_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
    (matchT:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(rp:0<r)(af:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    {Y:Type*}[TopologicalSpace Y](e:OpenPartialHomeomorph Q (ℝ×Y))
    (src:e.source=eAF.source)(depth:∀q∈e.source,(e q).1=Real.log ‖k q‖):
    ∃ l:ℝ,∀m≥l,
      let V:={q:Q|q∈e.source ∧ m<(e q).1}
      ∃ E:C30RTod5ActualDeepEndClock N V (fun q=>(e q).1),
        E.t=c30rTod5OriginalADMAffineClock N ∧ EqOn T E.t (c30rTod5ActualPhysicalSaturation N V):=by
  letI:=H.actualOrbitChartedSpace
  obtain ⟨R,Rr,Rp,Rc,Kt,Esource,Ks,Ki,cut⟩:=af
  have raw(q:Q)(qs:q∈k.source)(large:r<‖k q‖):∃u:H.FarLabel,H.actualTailQuotient u=q:=by
    let y:=k q
    have hy:y∈k.target:=k.map_source qs
    have h:=N.simultaneousCut y (Rp.trans_lt (Rr.trans large))
    let u:H.FarLabel:=⟨_,h.2.1⟩
    have K:=h.2.2.2 u rfl
    have read:(N.product (0,k.symm y)).val=(N.product (0,H.actualTailQuotient u)).val:=(cut y hy).trans K.symm
    have back:k.symm y=q:=k.left_inv qs
    rw [back] at read
    exact ⟨u,(congrArg Prod.snd (N.product.injective (Subtype.ext read))).symm⟩
  obtain ⟨b,Bp,A,readA,cutA⟩:=
    c30rTod5_one_unchanged_harmonic_outer_product_pays_its_full_actual_deep_clock_and_the_original_true_zero_time_cut
      N R r Rp Rc Rr rp k Kt cut raw Ks Ki
  let U:Set Q:={q|q∈k.source ∧ b<‖k q‖}
  refine ⟨Real.log b,?_⟩
  intro m he V
  have sub:V⊆U:=by
    intro q h
    have hs:q∈eAF.source:=src ▸ h.1
    rw [Esource] at hs
    have d:=depth q h.1
    have qn:0<‖k q‖:=rp.trans hs.2
    have bn:0<b:=rp.trans Bp
    have lg:Real.log b<Real.log ‖k q‖:=by rw [←d];exact he.trans_lt h.2
    exact ⟨hs.1,(Real.log_lt_log_iff bn qn).mp lg⟩
  have sat:c30rTod5ActualPhysicalSaturation N V⊆c30rTod5ActualPhysicalSaturation N U:=
    image_mono (preimage_mono sub)
  let E:C30RTod5ActualDeepEndClock N V (fun q=>(e q).1):={
    t:=A.t,ell:=A.ell,tS:=A.tS.mono sat,ellS:=A.ellS.mono sat
    readEll:=fun p P=>(A.readEll p (sub P)).trans (depth _ P.1).symm
    affine:=fun p P=>A.affine p (sub P),future:=fun x X=>A.future x (sat X)
    c:=A.c,k:=A.k,cp:=A.cp,kp:=A.kp,frame:=fun x X=>A.frame x (sat X)}
  refine ⟨E,readA,?_⟩
  rintro x ⟨p,hp,rfl⟩
  change T p.val=A.t p.val
  rw [readA,c30rTod5OriginalADMAffineClock,actual_recovery_extended_DOC_read_on_its_physical_source]
  exact (congrArg Prod.fst (matchT p)).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_ADM_harmonic_chart_pays_every_later_true_logarithmic_comparison_clock_on_its_own_matched_time
