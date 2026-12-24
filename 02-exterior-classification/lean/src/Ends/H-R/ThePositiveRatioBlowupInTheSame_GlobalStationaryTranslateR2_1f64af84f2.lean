import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm
import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm
import C30RSeatEndsTheGenuineTwoUnequalRatioRindlerWriterHasBothOfItsExactNormalJacobianColumnsAndItsOriginalAngularColumnsThroughEveryActualRescaledTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

/-- The signed terminal spatial point is taken from the actual doubled cut.
The compensated angular coordinate is the angle of the *current* event, so
the old zero-time label must be transported back by the actual old flow.
A global common time translate is unrestricted. -/
theorem the_unrounded_positive_mixed_angular_blowup_on_the_original_double_is_its_literal_true_four_dimensional_receiving_event_in_every_translated_time_window
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
 (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (j:Σ i,J i)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 {Z:Type*}[TopologicalSpace Z](mark:Y j.1≃ₜZ)(G:Ω×Z→M)(κ η l:ℝ)(P:StationaryFlow (Y j.1))
 (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
    H.flow.eval t (G ((r,r),mark y))=G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (k:Z)(B:OriginalCountedPhysicalRindlerPatch H G κ k)(center:Ω)(side T:ℝ)(signed:|side|=1)(w:E):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let r:=ε*(axisRead 1 w)
 let t:=axisRead 0 w
 let a:=center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=P.eval (-t) (mark.symm (B.θ.symm a))
 let signedZ:=L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 u)
 let q:=((C.chart (.inr j)).symm signedZ).val.2.val
 let x:=c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape 1 1 κ w
 (1/4 ≤ axisRead 1 w) → (r ∈ Ioo (0:ℝ) η) → (l < -Real.log r) → (a ∈ B.θ.target) →
 (u ∈ (θ j.1 j.2).source) → (signedZ ∈ (C.chart (.inr j)).target) →
 ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))) ∈ truePositiveNormalSquare η) → (x ∈ B.O) →
 (N.product (T+t,q)).val=H.flow.eval T (B.X x):=by
 intro C ε r t a u signedZ q x win rp deep angular old live wedge inside
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have rr:c30rTod5NativeSignedAffineRadius false ε g (L.symm signedZ).1=r:=by
   rw [show L.symm signedZ=(side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 u) from L.symm_apply_apply _]
   change ε/4+|side*g*ε*((axisRead 1 w)-1/4)|/g=ε*(axisRead 1 w)
   rw [abs_mul,abs_mul,abs_mul,signed,abs_of_pos gp,abs_of_pos ep,abs_of_nonneg (sub_nonneg.mpr win)]
   field_simp [gp.ne'] <;> ring
 have back:(θ j.1 j.2).symm (L.symm signedZ).2=u:=by
   rw [show L.symm signedZ=(side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 u) from L.symm_apply_apply _]
   exact (θ j.1 j.2).left_inv old
 have eqQ:q=(e j.1).symm (-Real.log r,u):=by
   have h:=(c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gp shape signedZ live).2.2.2.2.2.1
   change (e j.1).symm (-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm signedZ).1),(θ j.1 j.2).symm (L.symm signedZ).2)=q at h
   rw [rr,back] at h;exact h.symm 
 have zoom:x 0=r*Real.exp (κ*t) ∧ x 1=r*Real.exp (-(κ*t)) ∧ (x 2,x 3)=a:=by
   dsimp only [x,r,t,a]
   constructor
   · simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;> ring
   constructor
   · simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;> ring
   · apply Prod.ext <;>simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead]
 have current:P.eval t u=mark.symm (B.θ.symm a):=by dsimp only [u];rw [←P.add,add_neg_cancel,P.zero]
 have zero:(N.product (0,q)).val=G ((r,r),mark u):=by rw [eqQ,event (-Real.log r) deep u,neg_neg,Real.exp_log rp.1]
 obtain ⟨_,_,phys,_,_⟩:=B.positive_room x inside (zoom.1.symm ▸ mul_pos rp.1 (Real.exp_pos _)) (zoom.2.1.symm ▸ mul_pos rp.1 (Real.exp_pos _))
 have actual:G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),B.θ.symm a)=B.X x:=by
   rw [zoom.1,zoom.2.1,zoom.2.2] at phys;exact phys.symm
 rw [N.flow,H.flow.add,zero,flight r rp t u wedge,current,mark.apply_symm_apply,actual]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unrounded_positive_mixed_angular_blowup_on_the_original_double_is_its_literal_true_four_dimensional_receiving_event_in_every_translated_time_window
