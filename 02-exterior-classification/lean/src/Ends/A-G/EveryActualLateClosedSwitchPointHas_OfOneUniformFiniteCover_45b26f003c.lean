import C30RSeatEndsTheSameCompactPhysicalPowerAndJetCoverAutomaticallyStaysInsideItsActualSignedGaussianWritersAtEveryPointOfBothClosedSwitchEdges
import C30RSeatEndsEveryActualClosedBandPointChoosesOneOfTheFinitePhysicalReceivingAnglesWithoutChangingItsSignedPageRadialSlotOrItsOldSideOfTheInstalledFilling
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel
variable {Q I:Type*}[TopologicalSpace Q][Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- The cut, signed page, old receiving chart and genuine point are chosen *after*
the uniform constants and the finite angular cover.  Thus a point on the other seam
cannot force an additional compact cover or require a different canonical cap. -/
theorem every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)
 (i:I)(a:Y i→OpenPartialHomeomorph (Y i) Ω)(room:Y i→Set Ω)
 (O:Y i→Set E)(μ ν κ η l:ℝ)(Power Jet:Y i→Set Ω→ℝ→ℝ→Prop)
 (uniform:ActualUniformClosedSwitchCoverWithItsTruePhysicalDomains a (fun k=>(θ i k).source) room O μ ν κ η l Power Jet):
 ∃(F:Finset (Y i))(K:Y i→Set (Y i))(δ m₀ B:ℝ),0<δ ∧ 0<m₀ ∧ 0≤B ∧
 ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,Y i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L I),R.label=Sigma.fst→
 ∀(j₀:Y i)(home:Bool×Q)(g:ℝ),0<g→
 ∀point:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)),
 point∈R.physicalRoom (.switch ⟨i,j₀⟩ home)→
 let ε:=c30rTod5OriginalRatioScale false (c i)
 let C:=A.closedWrittenDoubleCover.repackNative L
 let label:=(e i point.val.2.val).2
 (R.lo i=g*(ε/4))→(R.hi i=g*(3*ε/4))→R.lo i≤D.radius point.val.2.val→D.radius point.val.2.val≤R.hi i→ε<δ→
 ∃k∈F,let U:=(a k) '' K k
 let w:=C.chart (.inr ⟨i,k⟩) point
 let ξ:=(L.symm w).1
 let old:=(θ i k).symm (L.symm w).2
 old=label ∧ old∈(a k).source ∧ (a k) old∈U ∧ point∈R.physicalRoom (.switch ⟨i,k⟩ home) ∧
 ξ=point.val.1 ∧ g*(ε/4)≤|ξ| ∧ |ξ|≤g*(3*ε/4) ∧
 IsCompact U ∧ U⊆room k ∧ actualPhysicalPowerOriginAdmission (O k) μ ν κ η l U δ ∧
 ∃rp m rj M:ℝ,ε<rp ∧ m₀≤m ∧ ε<rj ∧ M≤B ∧ Power k U rp m ∧ Jet k U rj M:=by
 classical
 obtain ⟨F,K,δ,m₀,B,dp,mp,bp,cover,price⟩:=uniform
 refine ⟨F,K,δ,m₀,B,dp,mp,bp,?_⟩
 intro c p φ D L A dom read R lab j₀ home g gp point active ε C label lo hi xl xh εs
 obtain ⟨k,kf,kin,sw,ξeq,absrad,loξ,hiξ,coord,oldLabel⟩:=
   every_point_on_the_actual_closed_inner_switch_can_be_received_in_a_member_of_the_finite_physical_angular_cover_on_the_very_same_page_without_changing_the_actual_signed_radius
     e c p θ D L A dom read R lab i j₀ home g gp F K cover (fun k h y hy=>((price k h).2.1 hy).2) point active lo hi xl xh
 obtain ⟨kc,inside,uc,ur,domain,rp,m,rj,M,dr,mm,dj,mb,pow,jet⟩:=price k kf
 refine ⟨k,kf,?_⟩
 intro U w ξ old
 have eq:old=label:=oldLabel
 refine ⟨eq,eq.symm ▸ (inside kin).1,?_,sw,ξeq,loξ,hiξ,uc,ur,domain,rp,m,rj,M,εs.trans_le dr,mm,εs.trans_le dj,mb,pow,jet⟩
 exact eq.symm ▸ (show (a k) label∈U from ⟨label,kin,rfl⟩)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_inner_switch_point_on_both_closed_edges_has_a_receiver_from_the_same_finite_cover_with_both_paid_estimates_and_its_actual_differentiation_domain
