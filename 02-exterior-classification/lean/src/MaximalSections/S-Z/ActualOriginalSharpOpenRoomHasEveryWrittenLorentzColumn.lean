import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RTod5TheSameUnchangedRawMetricProducesItsOpenTrueParameterRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5_true_linear_chart_pair_reads_its_actual_matrix_product
    (F : SpaceTimeModel→L[ℝ]SpaceTimeModel) (u : SpaceTimeModel) (i : Ix4) :
    (∑ j : Ix4,F (eAxis j) i*u j)=F u i := by
  let P : SpaceTimeModel→L[ℝ]ℝ := (axisRead i).comp F
  calc
    _ = ∑ j : Ix4,P (u j • eAxis j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul]
      change F (eAxis j) i*u j=u j*F (eAxis j) i
      ring
    _ = _ := by rw [←map_sum,sum_smul_eAxis]; rfl

set_option maxHeartbeats 0 in
/-- The same exact source product and its true inverse differential
turn every ambient Lorentz frame on the physical open parameter
region into the four written original columns. Crucially this also
holds just beyond the closed continuation band whenever the physical
rank denominators remain positive; the PDE chamber is honestly open.
The actual unchanged s=1 source is included without f<1. -/
theorem c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) :
    let U := c30rTod5ActualOpenRawSharpRoom D Q p
    let G := fun s=>c30rGSharpFromOriginal D Q p s
    IsOpen U ∧
    (∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 a b) U) ∧
    ∀ z∈U,(G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
      ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (G z.1 z.2) u v=graphMinkowskiPair (F u) (F v) := by
  intro U Family
  obtain ⟨Uo,GS,C⟩ :=
    c30rTod5_raw_sharp_room_is_genuinely_open_and_jointly_smooth_in_the_same_parameter_and_all_original_columns D Q p
  refine ⟨Uo,GS,?_⟩
  rintro ⟨s,z⟩ ZU
  let G := Family s
  change (G z).det<0 ∧ (G z).transpose=G z ∧
    ∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,actualFillingPair4 (G z) u v=graphMinkowskiPair (F u) (F v)
  let x := c30rSourceRoom D p z
  have Z : c30rInsideSource H p z := ZU.1
  obtain ⟨J,Jr⟩ :=
    c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph D p z Z
  have raw : ∃ A : TVec x≃L[ℝ]SpaceTimeModel,
      ∀ u v,c30rGlobalSharpTensor Q s x u v=graphMinkowskiPair (A u) (A v) := C (s,z) ZU
  obtain ⟨A,hr⟩ := raw
  let F := J.trans A
  let K : R4 := fun a i=>F (eAxis i) a
  have read (u v : SpaceTimeModel) : chartB G z u v=graphMinkowskiPair (F u) (F v) := by
    rw [c30rTrueSharpChartAllTangentRead D Q p s z Z]
    change c30rGlobalSharpTensor Q s x ((mfderiv STModel STModel (c30rSourceRoom D p) z) u)
      ((mfderiv STModel STModel (c30rSourceRoom D p) z) v)=_
    rw [←Jr]
    exact hr (J u) (J v)
  have mat : G z=K.transpose*ηLorentzFour*K := by
    ext i j
    rw [show G z i j=c30rGlobalSharpTensor Q s x
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis i))
      (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis j)) from
      c30rEveryChartReadsSameSharpGlobalTensor D Q p s z Z i j,
      ←Jr,hr,actual_lorentz_normal_matrix,Matrix.mul_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [Matrix.mul_diagonal,lorentzSign,K]
    rfl
  let L : R4 := fun a i=>F.symm (eAxis i) a
  have inv : L*K=1 := by
    ext i j
    have h := c30rTod5_true_linear_chart_pair_reads_its_actual_matrix_product
      F.symm.toContinuousLinearMap (F (eAxis j)) i
    change (∑ k : Ix4,L i k*K k j)=F.symm (F (eAxis j)) i at h
    rw [F.symm_apply_apply] at h
    simpa only [Matrix.mul_apply,Matrix.one_apply,eAxis] using h
  have kn : K.det≠0 := by
    intro eq
    have e := congrArg Matrix.det inv
    rw [Matrix.det_mul,eq,mul_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have d : (G z).det= -(K.det^2) := by
    rw [mat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ηLorentzFour_det]
    ring
  have Sym : ∀ i j,G z i j=G z j i := by
    intro i j
    change c30rGSharpFromOriginal D Q p s z i j=c30rGSharpFromOriginal D Q p s z j i
    have m := c30rEveryChartReadsSameSharpGlobalTensor D Q p s z Z
    rw [m i j,m j i,←Jr,hr,hr]
    unfold graphMinkowskiPair
    simp only [mul_comm]
  refine ⟨d.trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero kn)),?_,F,?_⟩
  · ext i j
    rw [Matrix.transpose_apply,Sym]
  · intro u v
    have swap : chartB G z u v=chartB G z v u := by
      rw [read,read]
      unfold graphMinkowskiPair
      simp only [mul_comm]
    rw [←read u v,swap,chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring


end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_open_sharp_parameter_room_is_one_full_native_Lorentz_chart_family
