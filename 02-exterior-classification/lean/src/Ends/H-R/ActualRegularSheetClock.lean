import C30RSeatEndsContinuousSheet
import C30RSeatEndsSmoothPhysicalTime
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The *same original section* constructs a joint stationary time, not just
a period clock, on every actual nonempty compact invariant single-sign
part. It is continuous, with strictly positive derivative in the future-labelled affine
normalization, full on each swept fibre and proper on closed time bands.
The sign adjustment means the returned time advances by the actual Killing
parameter, including on an original past component. This does not identify
different end-times with a single global temporal function in the DOC. -/
theorem R20_produces_a_regularized_all_real_stationary_clock_whose_affine_derivative_is_strictly_positive_everywhere_on_the_same_true_pure_sheet
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet
    ∃(F:ℝ→E→E)(v:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E v ∧ Continuous (fun z:ℝ×E=>F z.1 z.2) ∧
     (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
     ∀up:Bool,let Q:=if up then H else H.horizonTimeReverse
      ∃W:(p:M)→TVec p,(∀x:E,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       ∀C:Set E,IsCompact C→C.Nonempty→∀fixed:∀s (x:C),F s x.val∈C,
        (∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus))→
        let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,fixed s x⟩:C)
        let L:=fun x:C=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (v x.val).2.2 (W x.val.val.point))
        ∃d:ℝ→C→ℝ×ℝ,Continuous (fun z:ℝ×C=>d z.1 z.2) ∧
          (∀s y,let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧ ∀b,ActualAffineRead H (L y) w b→b=d s y) ∧
          let e:=orientedStationaryTime up
          let P':=fun t:ℝ=>P (e t);let d':=fun t:ℝ=>d (e t)
          let Ω:=SweptAffineSet d';let G:=sweptAffineMovement P d
          ∃gate:ℝ→ℝ,ContDiff ℝ ∞ gate ∧ let U:=regularPhysicalSheetTime P' d' gate;let V:=fun w=>e (U w)
            ContinuousOn V Ω ∧ (∀s w,w∈Ω→V (G s w)=V w+s) ∧
            (∀y r,(r,y)∈Ω→∃v>0,HasDerivAt (fun b:ℝ=>U (b,y)) v r) ∧
            (∀y,Surjective (fun t:ℝ=>V ((d' t y).1,y))) ∧
            ∀lo hi:ℝ,IsCompact ((fun w:Ω=>V w.val) ⁻¹' Icc lo hi):=by
  intro E
  obtain ⟨F,v,mv,fc,zf,gf,regions⟩:=the_same_original_R20_section_has_one_all_time_jointly_continuous_affine_clock_on_every_compact_invariant_ordinary_angle_subset R
  refine ⟨F,v,mv,fc,zf,gf,?_⟩
  intro up Q
  obtain ⟨W,wt,_,clocks⟩:=regions up
  refine ⟨W,wt,?_⟩
  intro C compact notempty fixed ord P L
  obtain ⟨d,dc,rd,zero,law,A,ap,strict⟩:=clocks C compact fixed ord
  refine ⟨d,dc,rd,?_⟩
  intro e P' d' Ω G
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  letI :Nonempty C:=notempty.to_subtype
  have ec:Continuous e:=stationary_oriented_time_continuous up
  have ez:e 0=0:=by cases up <;> simp [e,orientedStationaryTime]
  have eid(s:ℝ):e (e s)=s:=stationary_oriented_time_squared up s
  have eg(s t:ℝ):e (s+t)=e s+e t:=by cases up <;> simp [e,orientedStationaryTime,add_comm]
  have pc:Continuous (fun z:ℝ×C=>P z.1 z.2):=(fc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have pg(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=Subtype.ext (gf s t y.val)
  have pz(y:C):P 0 y=y:=Subtype.ext (zf y.val)
  have paid(s:ℝ)(y:C):let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧ ∀b,ActualAffineRead H (L y) w b→b=d s y:=rd s y
  have old:=genuine_stationary_read_cocycle H L P d pz pg paid
  obtain ⟨gate,smooth,ucont,shift,derivative,full,bands⟩:=an_original_swept_affine_sheet_has_one_true_continuous_translating_clock_with_strictly_positive_derivative_at_every_attained_affine_position P' (pc.comp ((ec.comp continuous_fst).prodMk continuous_snd)) (fun y=>by change P (e 0) y=y;rw [ez,pz]) (fun s t y=>by change P (e (s+t)) y=P (e s) (P (e t) y);rw [eg,pg]) d' (dc.comp ((ec.comp continuous_fst).prodMk continuous_snd)) (fun s y=>(paid (e s) y).1.2.1) (fun y=>by change d (e 0) y=_;rw [ez];exact zero _) (fun s t y=>by change d (e (s+t)) (P (e s) y)=_;rw [eg];exact old (e s) (e t) y) A ap (fun s t h y=>strict (e s) (e t) (by cases up <;> simp [e,orientedStationaryTime] at * <;> linarith) y)
  refine ⟨gate,smooth,?_⟩
  intro U V
  refine ⟨ec.continuousOn.comp ucont (mapsTo_univ _ _),?_,derivative,?_,?_⟩
  · intro s w hw
    have m:=shift (e s) w hw
    have act:sweptAffineMovement P' d' (e s) w=G s w:=by simp only [sweptAffineMovement,P',d',G,eid]
    change e (U (G s w))=e (U w)+s
    have same:U (sweptAffineMovement P' d' (e s) w)=U w+e s:=m
    rw [←act,same,eg,eid]
  · intro y r
    obtain ⟨t,tv⟩:=full y (e r)
    exact ⟨t,(congrArg e tv).trans (eid r)⟩
  · intro lo hi
    cases up with
    | true => exact bands lo hi
    | false =>
      have eq:((fun w:Ω=>V w.val) ⁻¹' Icc lo hi)=((fun w:Ω=>U w.val) ⁻¹' Icc (-hi) (-lo)):=by
        ext w;change (lo≤ -U w.val ∧ -U w.val≤hi) ↔ (-hi≤U w.val ∧ U w.val≤ -lo)
        constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
      rw [eq];exact bands _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.R20_produces_a_regularized_all_real_stationary_clock_whose_affine_derivative_is_strictly_positive_everywhere_on_the_same_true_pure_sheet
