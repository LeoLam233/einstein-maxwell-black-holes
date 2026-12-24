import C30RSeatEndsThePositiveRadialVectorOfTheCountedOriginalGaussianExponentialKeepsItsTruePastNullOrientationInTheSameNormalizedMaterialTimeDirectionAllAcrossItsUniformPhysicalCollarR4
import C30RTod5TheActualDegeneratePowerClockUsesTheSameSixOriginalGaussianSlotsForItsAbsoluteAndRelativePhysicalMarginsR2

namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => ℝ×(ℝ×(ℝ×ℝ))

theorem c30rTod5_the_original_gaussian_coordinate_basis_has_its_exact_four_material_reads :
    ∀ i:Ix4,actualSingleNullCollarRead (eAxis i)=
      ((if i=1 then 1 else 0),((if i=0 then 1 else 0),
      (if i=2 then 1 else 0,if i=3 then 1 else 0))) :=
  (the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart
    (1:ℝ) zero_lt_one (univ:Set (ℝ×(ℝ×ℝ))) isOpen_univ).1

theorem c30rTod5_every_real_time_and_angular_read_has_its_literal_native_gaussian_coordinate
    (r s x y:ℝ) :
    ∃ z:SpaceTimeModel,actualSingleNullCollarRead z=(r,s,x,y) := by
  let K:=actualSingleNullCollarRead
  let z:= r • eAxis 1+s • eAxis 0+x • eAxis 2+y • eAxis 3
  have b := c30rTod5_the_original_gaussian_coordinate_basis_has_its_exact_four_material_reads
  refine ⟨z,?_⟩
  change K z=(r,s,x,y)
  ext <;> simp [z,K,actualSingleNullCollarRead,eAxis,axisRead]

/-- In its actual chart a material radial velocity is the actual
Jacobian applied to the literal radial column. The sign is transferred
back once, from the given normalized material time orientation. -/
theorem c30rTod5_in_the_literal_gaussian_room_the_same_exponential_null_velocity_orients_the_original_radial_leg
    (H:ClassificationInput (M:=M) (S:=S)) (up:Bool) {C:Type*}
    (J:ℝ→ℝ×C→M) (a:ℝ×ℝ→C) (z:SpaceTimeModel) :
    let Q:=if up then H else H.horizonTimeReverse
    let K:=actualSingleNullCollarRead
    let x:=K z
    let w:ℝ×C:=(x.2.1,a x.2.2)
    let r:=x.1
    let Y:=fun z:SpaceTimeModel=>J (K z).1 ((K z).2.1,a (K z).2.2)
    let σ:=orientedStationaryTime up 1
    MDifferentiableAt STModel STModel Y z →
    Q.g (J r w) (velocity (fun s=>J s w) r) (velocity (fun s=>J s w) r)=0 →
    0<Q.g (J r w) (velocity (fun s=>J s w) r) (Q.timeDirection (J r w)) →
    FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1)) := by
  intro Q K x w r Y σ ys null ori
  let L : ℝ→SpaceTimeModel := fun h=>z+(h-r) • eAxis 1
  have Lr : L r=z := by simp [L]
  have K₁ : K (eAxis 1)=((1:ℝ),(0:ℝ×(ℝ×ℝ))) := by
    change actualSingleNullCollarRead (eAxis 1)=((1:ℝ),((0:ℝ),((0:ℝ),(0:ℝ))))
    simpa using c30rTod5_the_original_gaussian_coordinate_basis_has_its_exact_four_material_reads (1:Ix4)
  have readL (h:ℝ) : K (L h)=(h,x.2) := by
    change K (z+(h-r) • eAxis 1)=(h,x.2)
    rw [map_add,map_smul,K₁]
    refine Prod.ext ?_ ?_
    · change r+(h-r)*1=h
      ring
    · change x.2+(h-r) • (0:ℝ×(ℝ×ℝ))=x.2
      simp
  have readY : Y ∘ L = (fun h:ℝ=>J h w) := by
    funext h
    change J (K (L h)).1 ((K (L h)).2.1,a (K (L h)).2.2)=J h w
    rw [readL]
  have dL : HasDerivAt L (eAxis 1) r := by
    simpa only [one_smul,L,id_eq] using (((hasDerivAt_id r).sub_const r).smul_const (eAxis 1)).const_add z
  have mL : HasMFDerivAt RModel STModel L r
       (ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr dL.hasFDerivAt
  have mY : MDifferentiableAt STModel STModel Y (L r) := Lr.symm ▸ ys
  have c := (mY.hasMFDerivAt.comp r mL).mfderiv
  rw [Lr,readY] at c
  have vel : velocity (fun h:ℝ=>J h w) r=mfderiv STModel STModel Y z (eAxis 1) := by
    unfold velocity
    rw [c]
    change (mfderiv STModel STModel Y z) ((1:ℝ) • eAxis 1)=_
    rw [one_smul]
  have tip : mfderiv STModel STModel Y z (-σ • eAxis 1) =
      -σ • velocity (fun h:ℝ=>J h w) r := by
    let D : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel Y z
    change D (-σ • eAxis 1) = -σ • velocity (fun h:ℝ=>J h w) r
    exact (D.map_smul (-σ) (eAxis 1)).trans (congrArg (fun v:SpaceTimeModel=>-σ • v) vel.symm)
  rw [tip]
  cases up with
  | false =>
    have sg : -σ=1 := by norm_num [σ,orientedStationaryTime]
    rw [sg,one_smul]
    refine ⟨null.le,?_⟩
    change 0 < H.g (J r w) (velocity (fun h=>J h w) r) (-H.timeDirection (J r w)) at ori
    rw [map_neg] at ori
    exact neg_pos.mp ori
  | true =>
    have sg : -σ= -1 := by norm_num [σ,orientedStationaryTime]
    rw [sg,neg_one_smul]
    constructor
    · simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg]
      exact null.le
    · simp only [map_neg,ContinuousLinearMap.neg_apply]
      exact neg_neg_of_pos ori

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_real_time_and_angular_read_has_its_literal_native_gaussian_coordinate
#print axioms EMClassification.Tod4.c30rTod5_in_the_literal_gaussian_room_the_same_exponential_null_velocity_orients_the_original_radial_leg
