import C30RSeatEndsTheSameActualOrdinaryGaussianSharpRimHasOneClosedPhysicalAngularCoverOneLateTruncationAndUniformConstantsForBothInstalledPowerBarriersAndTheWholeMetricJetR2
import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.StationaryRicci
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
variable {Q I:Type*}[TopologicalSpace Q][Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]

/-- This is dispatch on a point already belonging to the installed physical double,
not the assertion that an abstract angle atlas covers its own chart domains. The old
comparison chart stays fixed.  The two closed edges and either page are kept. -/
theorem every_point_on_the_actual_closed_inner_switch_can_be_received_in_a_member_of_the_finite_physical_angular_cover_on_the_very_same_page_without_changing_the_actual_signed_radius
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
 (θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
 (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,Y i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (R:C30RTod5ActualSameTruncationShellRoster A L I)(lab:R.label=Sigma.fst)
 (i:I)(j₀:Y i)(home:Bool×Q)(g:ℝ)(gp:0<g)
 (F:Finset (Y i))(K:Y i→Set (Y i))(cover:∀y,∃k∈F,y∈K k)(live:∀k∈F,K k⊆(θ i k).source)
 (x:ActualFillingDouble (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)))
 (xr:x∈R.physicalRoom (.switch ⟨i,j₀⟩ home)):
 let ε:=c30rTod5OriginalRatioScale false (c i)
 let C:=A.closedWrittenDoubleCover.repackNative L
 let a:=(e i x.val.2.val).2
 (R.lo i=g*(ε/4))→(R.hi i=g*(3*ε/4))→
 R.lo i≤D.radius x.val.2.val→D.radius x.val.2.val≤R.hi i→
 ∃k∈F,a∈K k ∧ x∈R.physicalRoom (.switch ⟨i,k⟩ home) ∧
 let z:=L.symm (C.chart (.inr ⟨i,k⟩) x)
 z.1=x.val.1 ∧ |z.1|=D.radius x.val.2.val ∧ g*(ε/4)≤|z.1| ∧ |z.1|≤g*(3*ε/4) ∧
 z.2=θ i k a ∧ (θ i k).symm z.2=a:=by
 intro ε C a low high xl xh
 obtain ⟨k,kf,ak⟩:=cover a
 have sa:a∈(θ i k).source:=live k kf ak
 have old:x∈(C.chart (.inr ⟨i,j₀⟩)).source:=xr.1
 have xold:x.val.2∈(A.terminal ⟨i,j₀⟩).source:=by
   change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr ⟨i,j₀⟩)).source at old
   rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr ⟨i,j₀⟩)] at old
   exact old
 have prev:x.val.2.val∈(c30rTod5PhysicalRimChart e p θ ⟨i,j₀⟩).source:=by rw [dom] at xold;exact xold
 have co:x.val.2.val∈(c30rTod5PhysicalRimChart e p θ ⟨i,k⟩).source:=⟨prev.1,prev.2.1,sa⟩
 have xn:x.val.2∈(A.terminal ⟨i,k⟩).source:=by rw [dom];exact co
 have sn:x∈(C.chart (.inr ⟨i,k⟩)).source:=by
   change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr ⟨i,k⟩)).source
   rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr ⟨i,k⟩)]
   exact xn
 have oldid:R.label ⟨i,j₀⟩=i:=congrFun lab _
 have newid:R.label ⟨i,k⟩=i:=congrFun lab _
 have tail:=xr.2.2
 rw [oldid] at tail
 have sw:x∈R.physicalRoom (.switch ⟨i,k⟩ home):=by
   refine ⟨sn,xr.2.1,?_⟩
   rw [newid]
   exact tail
 refine ⟨k,kf,ak,sw,?_⟩
 intro z
 have sides:z=(x.val.1,(A.terminal ⟨i,k⟩ x.val.2).2):=by
   change L.symm (L (A.writtenDoubleChart (.inr ⟨i,k⟩) x))=_
   rw [L.symm_apply_apply];rfl
 have absd:|x.val.1|=D.radius x.val.2.val:=by
   obtain ⟨⟨b,q⟩,r⟩:=x.property
   have first:x.val.1=(if b then D.radius q.val else -D.radius q.val):=(congrArg Prod.fst r).symm
   have sec:q=x.val.2:=congrArg Prod.snd r
   have pos:0≤D.radius q.val:=A.dnonneg q
   rw [first,←sec]
   cases b <;> simp [abs_of_nonneg pos]
 have yr:(A.terminal ⟨i,k⟩ x.val.2).2=θ i k a:=congrArg Prod.snd (read ⟨i,k⟩ _ xn)
 rw [sides]
 exact ⟨rfl,absd,low ▸ absd.symm ▸ xl,high ▸ absd.symm ▸ xh,yr,yr.symm ▸ (θ i k).left_inv sa⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_point_on_the_actual_closed_inner_switch_can_be_received_in_a_member_of_the_finite_physical_angular_cover_on_the_very_same_page_without_changing_the_actual_signed_radius
