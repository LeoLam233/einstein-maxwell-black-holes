import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteMetricHasItsTotallyGeodesicSphereAndExactNormalSplittingR3

/-! This is a consequence of the already selected actual attached
crossing atlas. The original labels are preserved and its measured
(h) on the double, rather than another even metric with the same centre,
has vanishing normal Levi-Civita slots on the entire finite face. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix Tod4 SpinEnd SpinClifford RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL
variable {M S I X Z:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][TopologicalSpace Z]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

theorem c30rTod2_the_same_measured_final_double_has_its_original_totally_geodesic_sphere_on_every_real_finite_label
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)](ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)(Uo:IsOpen U)(ρ:X≃ₜX)(r:X→ℝ)(pr:X→Z)(old:Q→Z)(V₀:I→Set Z)
    (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r pr old V₀)
    (A:ActualSpatialMetricAtlas X)
    (side:U={x|0<r x})(flip:∀x,r (ρ x)= -r x)(fix:∀x,r x=0→ρ x=x)
    (pays:∀x,x∉U→ρ x∉U→∃j,x∈(B.K j).chart.source ∧ A.chart x=(B.K j).chart ∧ A.metric x=(B.K j).gram)
    (angle:∀i,Y i≃ₜActualEndUnitSphere) :
    (∀i,Nonempty ({x:X|x∈B.rooms i ∧ r x=0}≃ₜActualEndUnitSphere)) ∧
    (∀x,r x=0→∃! i,x∈B.rooms i) ∧
    (∀x,ρ x=x↔r x=0) ∧
    ∀i x,x∈B.rooms i→ r x=0→
      ∃m:Σ j,↥(T.marks j),m.1=i ∧ x∈(B.K m).chart.source ∧
        A.chart x=(B.K m).chart ∧ A.metric x=(B.K m).gram ∧
        A.chart x x 0=0 ∧
        C30RTod2ActualFixedFaceHasItsOwnGeodesicAndNormalGram (A.metric x) (A.chart x x) := by
  letI : Nonempty U:=B.positivePoints
  refine ⟨fun i=>c30rTod2_the_zero_section_of_each_actual_attached_room_is_its_own_old_angular_sphere
    (B.rooms i) r (B.J i) (B.radial i) (angle i),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=B.roomCover x (by rw [hx];constructor <;> norm_num)
    refine ⟨i,hi,fun j hj=>?_⟩
    by_contra h
    exact Set.disjoint_left.mp (B.roomDisjoint h) hj hi
  · intro x
    constructor
    · intro h
      have e:=flip x
      rw [h] at e
      linarith only [e]
    · exact fix x
  · intro i x xi zero
    have notU:x∉U:=by
      rw [side];change ¬0<r x;rw [zero]; exact lt_irrefl 0
    have notR:ρ x∉U:=by
      rw [side];change ¬0<r (ρ x);rw [flip,zero,neg_zero]; exact lt_irrefl 0
    obtain ⟨m,xm,chart,gram⟩:=pays x notU notR
    let K:=B.K m
    obtain ⟨_,_,_,_,Ks,_,_,Kr,take,_,comp,symm,pos,_,_,_,_,_⟩:=B.actual m
    obtain ⟨xr,_⟩:=(Ks x).mp xm
    have mi:m.1=i:=by
      by_contra h
      exact Set.disjoint_left.mp (B.roomDisjoint h) xr xi
    have zK:K.chart x 0=0:=by
      have heq:=congrArg Prod.fst (Kr ⟨x,xr⟩)
      change K.chart x 0=2*T.a m.1*(B.J m.1 ⟨x,xr⟩).2.val at heq
      rwa [B.radial,zero,mul_zero] at heq
    have geom:=c30rTod2_the_same_actual_crossing_and_its_true_reflected_copy_force_its_own_normal_angular_gram_and_levi_civita_slots
      K ρ (fun v hv=>(take v hv).2) comp symm pos x xm zK
    refine ⟨m,mi,xm,chart,gram,?_,?_⟩
    · rw [chart]; exact zK
    · rw [chart,gram]; exact geom

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_measured_final_double_has_its_original_totally_geodesic_sphere_on_every_real_finite_label
