import C30RSeatEndsBothSignedPagesOfTheOneActualInstalledRadialSwitchReadTheirOwnTrueStationaryProductInTheExplicitPositiveRatioAndOriginalAngularLabel
import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2
import C30RSeatEndsTheCanonicalRawTensorInEveryActualPositiveSignedSwitchEqualsThePhysicalPullbackOnTheEntireSpaceTimeGermAtEveryParameterAndInEveryTrueScaledChartR3

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

/-- The sign here chooses the original positive or negative signed page.
The moving angular label is undone before the space-time product is read. -/
def actualChargedExtremeSignedSwitchInverse {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(σ d g ε:ℝ)(P:StationaryFlow C)
    (θ:OpenPartialHomeomorph C Ω)(k:C)(z:E):E:=
  let a:=c30rTod5CanonicalTravelSlots z
  let t:=σ*a.1/ε
  let y:=P.eval (-(σ*t)) ((chartAt Ω k).symm a.2.2)
  actualAxisRepack.symm (t,L (d*g*ε*(a.2.1-1/4),θ y))

/-- Exact pointwise on the genuine open overlap, not a formal limit on another
cap.  In particular time in the original product is allowed to be of order
1/ε.  No bound on derivatives of the angular action at this large time
is assumed. -/
theorem the_explicit_inverse_of_the_actual_charged_scaled_extreme_room_reads_the_identical_original_four_dimensional_event_on_either_positive_signed_switch_of_its_own_installed_cut
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,J i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σ i,J i)[ChartedSpace Ω (Y j.1)](k:Y j.1)
    (V:ℝ→ℝ×Y j.1→M)(Γ:Y j.1→ℝ)(Φ:Y j.1×ℝ→Y j.1)(P:StationaryFlow (Y j.1))
    (σ l η:ℝ)(sign:σ^2=1)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))
    (side:ℝ)(sg:|side|=1)(z:E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let a:=c30rTod5CanonicalTravelSlots z
    let t:=σ*a.1/ε
    let y:=P.eval (-(σ*t)) ((chartAt Ω k).symm a.2.2)
    let h:=actualChargedExtremeSignedSwitchInverse L σ side g ε P (θ j.1 j.2) k
    (actualAxisRepack (h z)).2∈(C.chart (.inr j)).target→
    0<ε→1/4<a.2.1→a.2.2∈(chartAt Ω k).target→y∈(θ j.1 j.2).source→
    l < -Real.log (ε*a.2.1) → Γ y*(ε*a.2.1)∈Ioo (0:ℝ) η→
    c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C (.inr j) (h z)=originalChargedScaledCorotatingEvent V k Γ Φ ε z:=by
  intro C ε a t y h ht ep ur qt yt deep good
  have actual:=the_explicit_coordinates_of_either_signed_positive_switch_page_recover_the_original_stationary_event_at_its_literal_material_radius_and_mark
    N e c p θ D L A dom read j g gp shape side t a.2.1 sg ur.le y yt ep ht
  refine actual.2.trans ?_
  have redo:P.eval (σ*t) y=(chartAt Ω k).symm a.2.2:=by
    change P.eval (σ*t) (P.eval (-(σ*t)) _) = _
    rw [←P.add,add_neg_cancel,P.zero]
  have near:P.eval (σ*t) y∈(chartAt Ω k).source:=redo.symm ▸ (chartAt Ω k).map_target qt
  have time:σ*ε*t=a.1:=by
    calc
      σ*ε*t = σ^2*a.1 := by dsimp only [t];field_simp [ep.ne'] <;> ring
      _=a.1:=by rw [sign,one_mul]
  have cte:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
     N (e j.1) V Γ Φ P σ l η invP invΦ comm flight event k ε a.2.1 (mul_pos ep (by linarith)) t y near deep good
  change (N.product (t,(e j.1).symm (-Real.log (ε*a.2.1),y))).val=
    originalChargedScaledCorotatingEvent V k Γ Φ ε (c30rTod5CanonicalTravelSlots.symm (σ*ε*t,a.2.1,(chartAt Ω k) (P.eval (σ*t) y))) at cte
  rw [time,redo,(chartAt Ω k).right_inv qt] at cte
  simpa only [Prod.mk.eta,a,c30rTod5CanonicalTravelSlots.symm_apply_apply] using cte

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_explicit_inverse_of_the_actual_charged_scaled_extreme_room_reads_the_identical_original_four_dimensional_event_on_either_positive_signed_switch_of_its_own_installed_cut
