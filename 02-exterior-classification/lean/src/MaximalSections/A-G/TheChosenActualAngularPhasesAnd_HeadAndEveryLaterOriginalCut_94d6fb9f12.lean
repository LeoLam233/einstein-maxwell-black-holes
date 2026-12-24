import C30RTod5TheSameMatchedClockKeepsEachChosenPhysicalCapItsExactReceivingAngleAndItsOwnNativeGeometricWitnessThroughEveryActualFillingR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v}{Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => (C30RBase H)
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)
local notation "Ang" => (C30RTod5SharpRimAngle Y)
local notation "Nov" => (C30RTod5SharpRimVectorModel (I:=I))

/-- One old early head is chosen before any of the later physical
cutoffs. Its past/future paths use the literal original unrounded
depth and each chosen native cap's actual angular action; separate
finite-room switch widths are kept small at every later cut. -/
theorem c30rTod5_the_actual_rim_phase_and_its_own_original_old_and_switch_widths_supply_a_single_early_head_with_all_later_physical_cut_bounds
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (B:letI:=H.actualOrbitChartedSpace;C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)
    (κ:I→ℝ)(l:Idx→ℝ)(sW:I→ℝ)(sWp:∀i,0<sW i):
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
    letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
    ∀ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
      (P:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
      (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
    (∀s y,G.Yfield none s y=0 ∧ G.Wfield none s y=0)→
    (∀i:I,∀s y,G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y)→
    (∀s>l none,∀y:Ang none,
       let curve (t:ℝ):M:=(N.product (t,(B.log none).symm (s,y))).val
       H.g (curve 0) (velocity curve 0) (velocity curve 0)<0)→
    (∀i:I,∃w>0,∀s>l (some i),Real.exp (-s)<w→∀y:Y i,
      let α:=if κ i=0 then (P i).ang+Real.exp (-s)*(P i).drift else (P i).ang
      let curve (t:ℝ):M:=(N.product (t,(B.log (some i)).symm (s,(P i).action.eval (-α*t) y))).val
      H.g (curve 0) (velocity curve 0) (velocity curve 0)<0)→
    let kind:Idx→C30RTod5OriginalCapType:=fun j=>j.elim .asymptoticallyFlat
      (fun i=>if κ i=0 then .degenerate else .nondegenerate)
    ∃ (F:∀i:Idx,StationaryFlow (Ang i))(amp wind floor:Idx→ℝ),
      (∀t y,(F none).eval t y=y) ∧
      (∀i,ContMDiff (RModel.prod 𝓘(ℝ,Nov i)) 𝓘(ℝ,Nov i) ∞
        (fun w:ℝ×Ang i=>(F i).eval w.1 w.2)) ∧
      (∀i s y,let v:=mfderiv RModel 𝓘(ℝ,Nov i) (fun t:ℝ=>(F i).eval t y) 0 (1:ℝ)
        G.Yfield i s y=amp i • v ∧ G.Wfield i s y=wind i • v) ∧
      (∀h:Idx→ℝ,(∀i,floor i<h i)→
        ∀i s,h i≤s→∀y:Ang i,
        let m:=match kind i with
          | .asymptoticallyFlat=>0
          | .nondegenerate=>amp i
          | .degenerate=>amp i+Real.exp (-s)*wind i
        let curve:ℝ→M:=fun t=>(N.product (t,(B.log i).symm (s,(F i).eval (-m*t) y))).val
        H.g (curve 0) (velocity curve 0) (velocity curve 0)<0) ∧
      ∀ h c:Idx→ℝ,(∀i,floor i<h i)→(∀i,h i<c i)→
        ∀i:I,c30rTod5OriginalRatioScale false (c (some i))<sW i:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI (i:I):ChartedSpace Ω (Y i):=B.ch (some i)
  intro X P G outside inside rawFar rawInner kind
  choose w wp raw using rawInner
  let F : ∀i:Idx,StationaryFlow (Ang i)
    | none=>⟨fun _ y=>y,fun _=>rfl,fun _ _ _=>rfl⟩
    | some i=>(P i).action
  let amp:Idx→ℝ:=fun j=>j.elim 0 (fun i=>(P i).ang)
  let wind:Idx→ℝ:=fun j=>j.elim 0 (fun i=>(P i).drift)
  let floor:Idx→ℝ:=fun j=>j.elim (l none) (fun i=>max (l (some i)) (max (-Real.log (w i)) (-Real.log (sW i/4))))
  refine ⟨F,amp,wind,floor,fun _ _=>rfl,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none=>exact contMDiff_snd
    | some i=>exact (P i).smooth
  · intro i s y v
    cases i with
    | none =>
      change G.Yfield none s y=(0:ℝ) • v ∧ G.Wfield none s y=(0:ℝ) • v
      simpa only [zero_smul] using outside s y
    | some i => exact ⟨(inside i s y).1.trans ((P i).angRead y),(inside i s y).2.trans ((P i).driftRead y)⟩
  · intro h floorh i s hs y m curve
    cases i with
    | none =>
      have q:l none<s:=(floorh none).trans_le hs
      exact rawFar s q y
    | some i =>
      have low:l (some i)≤floor (some i):=le_max_left _ _
      have rlow:-Real.log (w i)≤floor (some i):=(le_max_left _ _).trans (le_max_right _ _)
      have q:l (some i)<s:=(low.trans_lt (floorh (some i))).trans_le hs
      have r:-s < Real.log (w i):=by linarith only [(rlow.trans_lt (floorh (some i))).trans_le hs]
      have rwid:Real.exp (-s)<w i:=(Real.exp_lt_exp.mpr r).trans_eq (Real.exp_log (wp i))
      have mphys:m=(if κ i=0 then (P i).ang+Real.exp (-s)*(P i).drift else (P i).ang):=by
        by_cases z:κ i=0 <;> simp [m,kind,amp,wind,z]
      have same:curve=(fun t:ℝ=>(N.product (t,(B.log (some i)).symm
          (s,(P i).action.eval (-(if κ i=0 then (P i).ang+Real.exp (-s)*(P i).drift else (P i).ang)*t) y))).val):=by
        unfold curve
        change (fun t:ℝ=>(N.product (t,(B.log (some i)).symm (s,(P i).action.eval (-m*t) y))).val)=_
        rw [mphys]
      change H.g (curve 0) (velocity curve 0) (velocity curve 0)<0
      rw [same]
      exact raw i s q rwid y
  · intro h c Hf HC i
    have q:-Real.log (sW i/4)≤floor (some i):=(le_max_right _ _).trans (le_max_right _ _)
    have c0: -c (some i)<Real.log (sW i/4):=by linarith only [(q.trans_lt (Hf (some i))).trans (HC (some i))]
    have scale:Real.exp (-(c (some i)))<sW i/4:=(Real.exp_lt_exp.mpr c0).trans_eq
      (Real.exp_log (div_pos (sWp i) (by norm_num)))
    change 4*Real.exp (-(c (some i)))<sW i
    linarith only [scale]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rim_phase_and_its_own_original_old_and_switch_widths_supply_a_single_early_head_with_all_later_physical_cut_bounds
