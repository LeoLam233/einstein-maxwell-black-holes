import C30RSeatEndsBothOriginalNormalLegsOfTheRetainedSignedPhysicalChartAreExactlyTheDerivativesOfItsTrueTwoDimensionalFixedAngularSliceR3
import C30RSeatEndsTheActualTwoArmNormalFieldsAreCorrectedReciprocallyByTheirOwnSmoothFactorsOnTheirRealMaterialTransitionsWithoutChangingEitherMissingEndR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))
variable {M C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M][T2Space M]
 [TopologicalSpace C][ChartedSpace Ω C]

/-- A fixed material writer on the whole incident angular neighborhood
(and not a new chart chosen at every velocity) launches from the original
spacetime point with THE SAME normalized ordered normal pair. -/
theorem any_fixed_original_signed_writer_on_the_attained_seam_launches_its_full_two_normal_initial_state_with_the_same_original_point_future_and_past
    (J:ℝ→ℝ×C→M)(κ:ℝ)(x:C)(m₀:M)(j:Z→M)(writer:ActualPhysicalOverlapWrittenBy J κ x m₀ j)
    (m:C→M)(D:Set C)(v:C→ℝ)(oldF oldN:C→E)(up:Bool)
    (rec:∀y∈D,ActualPhysicalOverlapOfTheSameCompletedWedge J κ y (m y))
    (old:∀ᶠ y in 𝓝 x,y∈D→∀k:Z→M,ActualPhysicalOverlapWrittenBy J κ y (m y) k→
      let b:=chartAt Ω y y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
      let d:=mfderiv STModel STModel (k∘fun z:E=>(z 1,z 0,z 2,z 3)) p
      v y • d (if up then eAxis 0 else eAxis 1)=oldF y ∧
      (v y)⁻¹ • d (if up then eAxis 1 else eAxis 0)=oldN y):
    let η:=fun z:E=>(z 1,z 0,z 2,z 3)
    ∀ᶠ y in 𝓝 x,y∈D→let b:=chartAt Ω x y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
      (j∘η) p=m y ∧ ∀α β:ℝ,
        mfderiv STModel STModel (j∘η) p (α • (v y • (if up then eAxis 0 else eAxis 1))+β • ((v y)⁻¹ • (if up then eAxis 1 else eAxis 0)))=
          α • oldF y+β • oldN y:=by
  intro η
  have near:=a_single_signed_writer_recovers_the_full_two_normal_derivative_of_every_other_original_writer_at_every_nearby_material_angle J κ x m₀ j writer
  obtain ⟨_,⟨W,wo,win,regular,_⟩,_⟩:=writer
  let c:=chartAt Ω x
  have ac:ContinuousAt (fun y:C=>((0:ℝ),(0:ℝ),c y)) x:=continuousAt_const.prodMk (continuousAt_const.prodMk (c.continuousAt (mem_chart_source Ω x)))
  have wa:∀ᶠ y in 𝓝 x,((0:ℝ),(0:ℝ),c y)∈W:=by
    have center : ((0:ℝ),(0:ℝ),c x)∈W:=win
    have hn : W∈𝓝 ((0:ℝ),(0:ℝ),c x) := wo.mem_nhds center
    exact (ac.tendsto hn : (fun y:C=>((0:ℝ),(0:ℝ),c y)) ⁻¹' W ∈ 𝓝 x)
  filter_upwards [near,wa,old] with y same room cols
  intro yd b p
  obtain ⟨k,kw⟩:=rec y yd
  obtain ⟨point,_,jets⟩:=same (m y) k kw
  have kept:=kw
  obtain ⟨_,⟨O,_,mem,ks,_⟩,_⟩:=kw
  let c':=chartAt Ω y;let b':=c' y;let p':=b'.1 • eAxis 2+b'.2 • eAxis 3
  have js:MDifferentiableAt 𝓘(ℝ,Z) STModel j (0,0,b):=(regular _ room).2.mdifferentiableAt (by decide)
  have ksm:MDifferentiableAt 𝓘(ℝ,Z) STModel k (0,0,b') :=(ks _ mem).2.mdifferentiableAt (by decide)
  have Jcol:=the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns j b js
  have Kcol:=the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns k b' ksm
  let dj:E→L[ℝ]E:=mfderiv STModel STModel (j∘η) p;let dk:E→L[ℝ]E:=mfderiv STModel STModel (k∘η) p'
  have transfer(i:Bool):(dj (if i then eAxis 0 else eAxis 1):E)=dk (if i then eAxis 0 else eAxis 1):=by
    have eq:(mfderiv 𝓘(ℝ,Ω) STModel (actualWrittenNormalSlice j b) 0 : Ω→L[ℝ]E)=
      mfderiv 𝓘(ℝ,Ω) STModel (actualWrittenNormalSlice k b') 0:=jets
    have col:=congrArg (fun L:Ω→L[ℝ]E=>L (actualSignedArmNormalSlot i)) eq
    exact (Jcol i).1.trans ((Jcol i).2.symm.trans (col.trans ((Kcol i).2.trans (Kcol i).1.symm)))
  obtain ⟨oldf,oldn⟩:=cols yd k kept
  have F:v y • dj (if up then eAxis 0 else eAxis 1)=oldF y:=(congrArg (fun z:E=>v y • z) (transfer up)).trans oldf
  have N:(v y)⁻¹ • dj (if up then eAxis 1 else eAxis 0)=oldN y:=by
    have eq:dj (if up then eAxis 1 else eAxis 0)=dk (if up then eAxis 1 else eAxis 0):=by
      cases up <;> first | exact transfer true | exact transfer false
    exact (congrArg (fun z:E=>(v y)⁻¹ • z) eq).trans oldn
  refine ⟨?_,?_⟩
  · have pos:η p=((0:ℝ),0,b):=by ext <;> simp [η,p,eAxis]
    change j (η p)=m y
    rw [pos];exact point
  · intro α β
    change dj _=_
    simp only [map_add,map_smul,F,N]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_fixed_original_signed_writer_on_the_attained_seam_launches_its_full_two_normal_initial_state_with_the_same_original_point_future_and_past
