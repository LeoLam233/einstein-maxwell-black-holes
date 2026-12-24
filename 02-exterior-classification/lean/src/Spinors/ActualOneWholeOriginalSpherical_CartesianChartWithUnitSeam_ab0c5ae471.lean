import integration_tod3.SpinActualEveryOriginalCompactBoundaryProductProducesItsGenuineSignedCrossingChartOnTheConstructedDouble
import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart

/-! A whole compact signed collar is one real Cartesian annular
chart. No stereographic cut splits the physical marked face. The
actual signed clock s in (-L,L) maps to r=(L+s)/(L-s); the seam is
exactly r=1 and the genuine reflection is the reciprocal radius.
This supplies a single actual collar reference chart for spin gluing. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Metric Topology SpinClifford Tod4 SpinObstruction
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10700000

def actualSpinTrueSignedCollarRadialHomeomorph (L : ℝ) (Lp : 0<L) : Ioo (-L) L ≃ₜ Ioi (0:ℝ) where
  toFun := fun s=>⟨(L+s.val)/(L-s.val),div_pos (by linarith only [s.property.1]) (sub_pos.mpr s.property.2)⟩
  invFun := fun r=>⟨L*(r.val-1)/(r.val+1),by
    have rp : 0<r.val := r.property
    have d : 0<r.val+1 := by linarith only [rp]
    refine ⟨(lt_div_iff₀ d).mpr ?_,(div_lt_iff₀ d).mpr ?_⟩
    · nlinarith only [mul_pos Lp rp]
    · nlinarith only [Lp]⟩
  left_inv := by
    intro s
    apply Subtype.ext
    change L*((L+s.val)/(L-s.val)-1)/((L+s.val)/(L-s.val)+1)=s.val
    have d : L-s.val≠0 := (sub_pos.mpr s.property.2).ne'
    have e : (L+s.val)/(L-s.val)+1≠0 := by
      have h : 0<(L+s.val)/(L-s.val) := div_pos (by linarith only [s.property.1]) (sub_pos.mpr s.property.2)
      linarith only [h]
    field_simp [d,e,Lp.ne'] <;> ring
  right_inv := by
    intro r
    apply Subtype.ext
    change (L+L*(r.val-1)/(r.val+1))/(L-L*(r.val-1)/(r.val+1))=r.val
    have d : 0<r.val+1 := by have rp : 0<r.val := r.property; positivity
    have C : L-L*(r.val-1)/(r.val+1)=(2*L)/(r.val+1) := by field_simp [d.ne'];ring
    rw [C]
    field_simp [d.ne',Lp.ne']
    ring
  continuous_toFun := ((continuous_const.add continuous_subtype_val).div
    (continuous_const.sub continuous_subtype_val) (fun s=>(sub_pos.mpr s.property.2).ne')).subtype_mk _
  continuous_invFun := ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).div
    (continuous_subtype_val.add continuous_const) (fun r=>ne_of_gt (add_pos r.property zero_lt_one))).subtype_mk _

theorem actual_spin_the_original_signed_collar_radius_is_one_on_the_face_and_reciprocal_on_its_copy
    (L : ℝ) (Lp : 0<L) (s : Ioo (-L) L) :
    ((actualSpinTrueSignedCollarRadialHomeomorph L Lp s).val=1↔s.val=0) ∧
    (actualSpinTrueSignedCollarRadialHomeomorph L Lp ⟨-s.val,neg_lt_neg s.property.2,by linarith only [s.property.1]⟩).val=
      ((actualSpinTrueSignedCollarRadialHomeomorph L Lp s).val)⁻¹ := by
  have d : 0<L-s.val := sub_pos.mpr s.property.2
  constructor
  · change (L+s.val)/(L-s.val)=1↔s.val=0
    constructor
    · intro h
      have T := (div_eq_iff d.ne').mp h
      linarith only [T]
    · intro h
      rw [h,add_zero,sub_zero,div_self Lp.ne']
  · change (L+ -s.val)/(L- -s.val)=((L+s.val)/(L-s.val))⁻¹
    rw [show L+ -s.val=L-s.val from (sub_eq_add_neg _ _).symm,sub_neg_eq_add,inv_div]

variable {S : Type*} [TopologicalSpace S]

theorem actual_spin_the_whole_genuine_bifurcating_spherical_collar_is_one_open_crossing_chart_of_the_constructed_double
    (b : S→ℝ) (V : Set S) (Vo : IsOpen V) (L : ℝ) (Lp : 0<L)
    (C : V ≃ₜ ActualEndUnitSphere×Ico (0:ℝ) L)
    (read : ∀ x : V,(C x).2.val=b x.val)
    (w : actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V) :
    let U := actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V
    let J := actualSpinTrueSignedCompactDoubleCrossingProduct b V L C read
    ∃ e : OpenPartialHomeomorph (ActualSpinCompactHeightDouble b) SpaceModel,
      e.source=U ∧ e.target=({0}ᶜ:Set SpaceModel) ∧
      ∀ x : U,e x.val=((L+(J x).2.val)/(L-(J x).2.val)) • (J x).1.val := by
  intro U J
  let _ : Nonempty U := ⟨w⟩
  let V' := ({0}ᶜ:Set SpaceModel)
  let E : U ≃ₜ V' := (J.trans ((Homeomorph.refl ActualEndUnitSphere).prodCongr
    (actualSpinTrueSignedCollarRadialHomeomorph L Lp))).trans (homeomorphUnitSphereProd SpaceModel).symm
  let f : U→SpaceModel := fun y=>(E y).val
  have o : IsOpen U := actual_spin_the_genuine_crossing_room_is_open_in_the_same_real_double b V Vo
  have op : IsOpen V' := isOpen_compl_singleton
  have fe : IsOpenEmbedding f := op.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding
  let P := fe.toOpenPartialHomeomorph f
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U o
  have sP : P.source=univ := fe.toOpenPartialHomeomorph_source _
  have sI : I.source=univ := o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have tI : I.target=U := ActualSpatialMetricAtlas.restrictOpenInclusion_target _ _
  have tP : P.target=V' := by
    rw [show P.target=range f from fe.toOpenPartialHomeomorph_target _]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (E x).property
    · intro hy
      exact ⟨E.symm ⟨y,hy⟩,congrArg Subtype.val (E.apply_symm_apply ⟨y,hy⟩)⟩
  refine ⟨I.symm.trans P,?_,?_,fun x=>?_⟩
  · change I.target∩I.symm⁻¹'P.source=U
    rw [tI,sP,preimage_univ,inter_univ]
  · change P.target∩P.symm⁻¹'I.source=V'
    rw [tP,sI,preimage_univ,inter_univ]
  · have xI : I.symm x.val=x := by
      rw [←show I x=x.val from ActualSpatialMetricAtlas.restrictOpenInclusion_apply _ _ x]
      exact I.left_inv (sI.symm ▸ mem_univ x)
    change P (I.symm x.val)=_
    rw [xI,show P x=f x from congrFun (fe.toOpenPartialHomeomorph_apply f) x]
    rfl

def actualSpinRegisteredOriginalAnnularChart
    (b : S→ℝ) (V : Set S) (Vo : IsOpen V) (L : ℝ) (Lp : 0<L)
    (C : V ≃ₜ ActualEndUnitSphere×Ico (0:ℝ) L)
    (read : ∀ x : V,(C x).2.val=b x.val)
    (w : actualSpinCompactDoubleNeighbourhoodOverOneOriginalProduct b V) :
    OpenPartialHomeomorph (ActualSpinCompactHeightDouble b) SpaceModel :=
  Classical.choose
    (actual_spin_the_whole_genuine_bifurcating_spherical_collar_is_one_open_crossing_chart_of_the_constructed_double
      b V Vo L Lp C read w)

#print axioms actualSpinRegisteredOriginalAnnularChart
#print axioms actualSpinTrueSignedCollarRadialHomeomorph
#print axioms actual_spin_the_original_signed_collar_radius_is_one_on_the_face_and_reciprocal_on_its_copy
#print axioms actual_spin_the_whole_genuine_bifurcating_spherical_collar_is_one_open_crossing_chart_of_the_constructed_double
end
end EMClassification.Tod3.SpinEnd
