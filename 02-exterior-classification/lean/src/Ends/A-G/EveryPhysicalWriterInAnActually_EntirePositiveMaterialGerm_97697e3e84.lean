import C30RSeatEndsTheNamedCorrectedPhysicalWriterOfEachSignedGaussianArmRetainsItsOwnSmoothSpacetimeInverseThroughoutItsActualPositiveQuadrantR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => ModelWithCorners.prod I₂ I₂
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Retain the actual Gaussian chart, its native cut at its true clock,
and the SAME signed reweight of both normal coefficients. No independent
immersion of the marked ordinary face is supplied to change its atlas. -/
theorem each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
 (k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (up:Bool)(V:Set (edgeOf R.sectionSet))(inv:∀t y,y∈V→P t y∈V)(T a:ℝ)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (seam:Set ↥V)(Ur:↥V→Set ↥V)(write:↥V→Ω×↥V→M)
 (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up V inv T a B h seam Ur write):
 ∃ch:ChartedSpace Ω ↥V,letI:ChartedSpace Ω ↥V:=ch
 ∃man:IsManifold I₂ ∞ ↥V,letI:IsManifold I₂ ∞ ↥V:=man
 let pt:=fun y:↥V=>y.val.val.point
 ContMDiff I₂ STModel ∞ pt ∧ (∀y:↥V,∀v:Ω,v≠0→0<H.actualOrdinarySectionForm pt y v v) ∧
 ∃(J:ℝ→ℝ×↥V→M)(D:∀i:↥V,ActualNativeGaussianFermiWriter H J (Real.log a/T) T i)(v:↥V→ℝ),
  ContMDiff I₂ RModel ∞ v ∧ (∀y,0<v y) ∧ (∀i,IsOpen (Ur i) ∧ i∈Ur i) ∧
  (∀i z,write i z=actualArmSpacetimeRead J (Real.log a/T) i ((D i).e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)))) ∧
  ∀i:↥V,∀ᶠ z:Ω×↥V in 𝓝 (0,i),0<z.1.1→0<z.1.2→∃K:OpenPartialHomeomorph (Ω×↥V) M,
    z∈K.source ∧ write i=ᶠ[𝓝 z]K ∧ ContMDiffAt L STModel ∞ (write i) z ∧ ContMDiffAt STModel L ∞ K.symm (write i z):=by
 classical
 obtain ⟨ch,man,W,B₀,w,N,_,_,_,price,_,_,atlas,_⟩:=reg
 letI:ChartedSpace Ω ↥V:=ch
 letI:IsManifold I₂ ∞ ↥V:=man
 let Q:=if up then H else H.horizonTimeReverse
 let ℓ:=fun y:↥V=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (W y.val.val.point))
 let κ:=Real.log a/T
 let A:=fun z:↥V=>(B₀ T z).1/(a-1)
 let Z:=fun s:ℝ×↥V=>(H.originalCenteredAffinePhase (ℓ s.2) (Real.exp (κ*s.1-w s.2)-A s.2)).1
 let J:=fun (r:ℝ)(s:ℝ×↥V)=>Q.actualExpBase (Z s,r • N s)
 let τ:=fun y:↥V=>(Real.log (A y)+w y)/κ
 obtain ⟨terms,_,zs,_,_,_,ts,trace,_⟩:=price
 have zsm:ContMDiff (RModel.prod I₂) STModel ∞ Z:=zs
 have tsm:ContMDiff I₂ RModel ∞ τ:=ts
 have samept:(fun y:↥V=>y.val.val.point)=(fun y:↥V=>Z (τ y,y)):=funext (fun y=>(trace y).symm)
 have psm:ContMDiff I₂ STModel ∞ (fun y:↥V=>y.val.val.point):=by
   rw [samept];exact zsm.comp (tsm.prodMk contMDiff_id)
 obtain ⟨D,_,v,_,_,vs,vp,_,_,ws,eq,rms,_,_,_⟩:=atlas
 let X:=fun (i:↥V)(z:Ω×↥V)=>actualArmSpacetimeRead J κ i ((D i).e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)))
 have same:X=write:=eq
 have localRoom(i:↥V):IsOpen (Ur i) ∧ i∈Ur i:=ws ▸ rms i
 refine ⟨ch,man,psm,terms.2.2.2,J,D,v,vs,vp,localRoom,(fun i z=>(congrFun (congrFun same i) z).symm),?_⟩
 intro i
 rw [←same]
 exact the_named_corrected_fermi_flight_of_an_original_signed_arm_has_its_true_smooth_spacetime_inverse_on_the_same_positive_quadrant H J κ T i (D i) up v vs vp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer
