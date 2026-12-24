import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsAnySmoothlyNormalizedPositiveNormalFrameOfTheSameWhollyAttainedCountedEndRecoversTheLiteralOldMaterialPointAndItsUnchangedOriginalQuotientReferenceR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- Although the scalar gauge of the physical reference at an
independently supplied material mark need not be continuous by itself,
the ratio of two true observer gauges of the same mark is continuous.
Both are read in the *same* physical foot chart, and cancellation uses
the actual nonzero original outgoing leg. -/
theorem c30rTod5_the_ratio_of_two_genuine_observers_using_the_same_original_normal_leg_is_continuous_at_that_material_mark
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h₀ h₁:H.originalPhysicalSeparatedDoubleSurface→ℝ) (hp:∀m,0<h₁ m)
    (m:H.originalPhysicalSeparatedDoubleSurface)
    (f₀:SameOriginalMaterialObserverLegReading H B h₀ m)
    (f₁:SameOriginalMaterialObserverLegReading H B h₁ m) :
    ContinuousAt (fun y=>h₀ y/h₁ y) m := by
  classical
  let X:=H.originalPhysicalSeparatedDoubleSurface
  let q:=fun u:X=>u.val.point
  let A:=B m
  let Y:=OriginalCornerTransversePlane A.room.axis
  let p:=q m
  let e:=extChartAt STModel p
  let Q:=A.room.actualAngularLipImmersion
  let η:=A.room.actualDoubleAngle∘q
  let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
  obtain ⟨a₀,β₀,s₀,_,p₀,_,η₀,ηc,L₀⟩:=f₀
  obtain ⟨a₁,β₁,s₁,_,p₁,_,_,_,L₁⟩:=f₁
  let α₀ : X→ℝ:=a₀∘η
  let α₁ : X→ℝ:=a₁∘η
  have zA : η m=0 := η₀
  have c₀ : ContinuousAt α₀ m :=
    (show ContinuousAt a₀ (η m) from zA.symm ▸ s₀.continuousAt).comp ηc
  have c₁ : ContinuousAt α₁ m :=
    (show ContinuousAt a₁ (η m) from zA.symm ▸ s₁.continuousAt).comp ηc
  have pos : 0<α₁ m := by change 0<a₁ (η m);rw [zA];exact p₁
  have G : ContinuousAt (fun y=>α₀ y/α₁ y) m := c₀.div c₁ pos.ne'
  refine G.congr_of_eventuallyEq ?_
  filter_upwards [L₀,L₁,c₁.tendsto.eventually (Ioi_mem_nhds pos)] with y M₀ M₁ p₁y
  let v:=((B y).phase true).2
  have Mzero:=congrArg Prod.snd (M₀ 1 0)
  have Mone:=congrArg Prod.snd (M₁ 1 0)
  simp only [originalCornerNormalPhase,one_smul,zero_smul,add_zero,
    ActualDoubleAxisMark.gaugedOutgoing,map_smul] at Mzero Mone
  have both : ∃ u:SpaceTimeModel, h₀ y • v=α₀ y • u ∧ h₁ y • v=α₁ y • u := by
    refine ⟨_,Mzero,?_⟩
    exact Mone
  obtain ⟨u,v₀,v₁⟩:=both
  have vn:v≠0 := by
    have Ht := (B y).each_arbitrarily_gauged_true_outgoing_axis_has_its_own_positive_pair_and_half_normalized_reciprocal_incoming_axis 1 one_pos
    intro vz
    apply (ne_of_gt Ht.1)
    let met:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (q y)
    change met ((1:ℝ) • v) ((B y).phase false).2=0
    rw [one_smul,vz,map_zero,ContinuousLinearMap.zero_apply]
  have cancel:(α₁ y*h₀ y) • v=(α₀ y*h₁ y) • v := by
    rw [←smul_smul,←smul_smul,v₀,v₁,smul_smul,smul_smul,mul_comm]
  have zero : (α₁ y*h₀ y-α₀ y*h₁ y) • v=0 := by rw [sub_smul,cancel,sub_self]
  have identity := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right vn)
  exact (div_eq_div_iff (hp y).ne' (ne_of_gt (show 0<α₁ y from p₁y))).mpr (by
    simpa only [mul_comm (α₁ y) (h₀ y)] using identity)

/-- The single recut angle correction for the actual old D.b,
now with the continuity required for its global variable-time return.
This uses only the actual pair of observer-leg readings; it does not
assume that either observer gauge scalar was itself continuous. -/
theorem c30rTod5_the_same_old_counted_reference_in_the_true_normalized_corner_frame_has_one_globally_continuous_log_phase_correction
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(φc:Continuous φ)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (D:PhysicalReferenceForOneOriginalMark R c)
    (reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
    (h w:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    (read:∀y,SameOriginalMaterialObserverLegReading H B h (φ y))
    (wc:Continuous (fun y:↥c.val=>w (φ y))) :
    ∃ l:↥c.val→ℝ,Continuous l ∧
      ∀ (r:↥(Ioo (0:ℝ) D.a)) (y:↥c.val),
      let m:=φ y
      let p:=H.actualExpBase (m.val.point,
        (r.val*Real.exp (l y)*Real.exp (-w m)) • (B m).gaugedOutgoing (h m)+
        (r.val*Real.exp (-l y)*Real.exp (w m)) • (B m).gaugedIncoming (h m))
      ∃ j:H.actualOutsideOpen,j.val=p ∧ D.b (r,y)=H.actualOrbitProjection j := by
  classical
  obtain ⟨d,_,old,f,_,_,_,_,i,_,ad,_,_,_,oldpos,fc,oldread,_,reads,quot,_⟩:=reg
  let l:=fun y:↥c.val=>Real.log (old (φ y)/h (φ y))+f y+w (φ y)
  have rate : Continuous (fun y:↥c.val=>old (φ y)/h (φ y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (c30rTod5_the_ratio_of_two_genuine_observers_using_the_same_original_normal_leg_is_continuous_at_that_material_mark
      B old h hp (φ y) (oldread y) (read y)).comp φc.continuousAt
  have lograte : Continuous (fun y:↥c.val=>Real.log (old (φ y)/h (φ y))) :=
    rate.log (fun y=>(div_pos (oldpos (φ y)) (hp (φ y))).ne')
  refine ⟨l,(lograte.add fc).add wc,?_⟩
  intro r y m p
  let r':↥(Ioo (0:ℝ) d):=⟨r.val,ad ▸ r.property⟩
  refine ⟨i (r',y),?_,quot r r' rfl y⟩
  have E:Real.exp (l y)=old m/h m*Real.exp (f y)*Real.exp (w m):=by
    change Real.exp (Real.log (old m/h m)+f y+w m)=_
    rw [Real.exp_add,Real.exp_add,Real.exp_log (div_pos (oldpos m) (hp m))]
  have left:(r.val*Real.exp (l y)*Real.exp (-w m))*h m=(r.val*Real.exp (f y))*old m:=by
    rw [E,Real.exp_neg];field_simp [(hp m).ne'] <;> ring
  have right:(r.val*Real.exp (-l y)*Real.exp (w m))*(h m)⁻¹=(r.val*Real.exp (-f y))*(old m)⁻¹:=by
    rw [Real.exp_neg,E,Real.exp_neg];field_simp [(oldpos m).ne',(hp m).ne'] <;> ring
  have oldpoint: (i (r',y)).val=H.actualExpBase (m.val.point,
      (r.val*Real.exp (f y)) • (B m).gaugedOutgoing (old m)+(r.val*Real.exp (-f y)) • (B m).gaugedIncoming (old m)):=by
    simpa only [zero_add,originalCornerNormalPhase,r',m] using reads (r',y)
  have O(g:ℝ) : (B m).gaugedOutgoing g=g • (B m).gaugedOutgoing 1 := by
    simp [ActualDoubleAxisMark.gaugedOutgoing]
  have I(g:ℝ) : (B m).gaugedIncoming g=g⁻¹ • (B m).gaugedIncoming 1 := by
    let v:SpaceTimeModel:=((B m).phase true).2
    let n:SpaceTimeModel:=((B m).phase false).2
    let a:=H.g m.val.point
    have R:a (g • v) n=g*a v n:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L n) (a.map_smul g v)
    change (2*a (g • v) n)⁻¹ • n=g⁻¹ • ((2*a ((1:ℝ) • v) n)⁻¹ • n)
    rw [R,one_smul,smul_smul,show 2*(g*a v n)=g*(2*a v n) by ring,mul_inv_rev,mul_comm]
  rw [oldpoint]
  dsimp only [p]
  rw [O (h m),O (old m),I (h m),I (old m),smul_smul,smul_smul,smul_smul,smul_smul,left,right]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_ratio_of_two_genuine_observers_using_the_same_original_normal_leg_is_continuous_at_that_material_mark
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_old_counted_reference_in_the_true_normalized_corner_frame_has_one_globally_continuous_log_phase_correction
