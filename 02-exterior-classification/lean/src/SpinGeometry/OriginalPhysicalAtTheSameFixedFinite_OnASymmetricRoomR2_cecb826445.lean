import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2
import TOD4_GRAPH_FACE_ACTUAL_SMOOTH_SYMMETRIC_SHRINK_R2

/-! At the same finite reflection fixed point, the genuine time
column is odd and the stationary vector is even. The two are
orthogonal in the original Lorentz tensor. The stationary norm
is consequently nonnegative on that original axis. Its actual
one-plus-norm denominator is strictly positive in an open
symmetric room, with no spacetime point placed at an omitted corner. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem the_original_signed_finite_metric_and_its_odd_timelike_and_even_stationary_vectors_produce_the_positive_rank_denominator_in_the_same_symmetric_open_room
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (p : SpaceTimeModel) (pO : p∈O)
    (fixed : actualFaceReflectLinear p=p)
    (B : SpaceTimeModel→ChartBilinear) (T : SpaceTimeModel→SpaceTimeModel) (K : SpaceTimeModel)
    (bs : ContinuousOn B O) (ts : ContinuousOn T O)
    (turnK : actualFaceReflectLinear K= -K)
    (turnT : T (actualFaceReflectLinear p)=actualFaceReflectLinear (T p))
    (turnB : ∀v w,B (actualFaceReflectLinear p) (actualFaceReflectLinear v) (actualFaceReflectLinear w)=B p v w)
    (timelike : B p K K<0)
    (frame : ∃J:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀v w,B p v w=graphMinkowskiPair (J v) (J w)) :
    0≤B p (T p) (T p) ∧
    ∃U:Set SpaceTimeModel,IsOpen U ∧ p∈U ∧ U⊆O ∧
      MapsTo actualFaceReflectLinear U U ∧ ∀z∈U, (1/2:ℝ)<1+B z (T z) (T z) := by
  have TF : actualFaceReflectLinear (T p)=T p := by
    simpa only [fixed] using turnT.symm
  have mixt : B p K (T p)=0 := by
    have z := turnB K (T p)
    rw [fixed,turnK,TF] at z
    simp only [map_neg,_root_.neg_apply] at z
    linarith only [z]
  let d := Real.sqrt (-(B p K K))
  let n := d⁻¹ • K
  have d₂ : d^2= -(B p K K) := Real.sq_sqrt (neg_nonneg.mpr timelike.le)
  have nu : B p n n= -1 := by
    calc
      _=(d⁻¹)^2*B p K K := by
        simp only [n,map_smul,_root_.smul_apply,smul_eq_mul,pow_two]
        ring
      _=B p K K/d^2 := by rw [div_eq_mul_inv,inv_pow]; ring
      _=_ := by rw [d₂]; field_simp [timelike.ne]
  have nt : B p n (T p)=0 := by
    simp only [n,map_smul,_root_.smul_apply,smul_eq_mul,mixt,mul_zero]
  obtain ⟨J,read⟩:=frame
  have pos : 0≤B p (T p) (T p) := by
    by_cases h : T p=0
    · simp [h]
    · rw [read]
      exact (actualGraph_minkowski_orthogonal_to_unit_timelike_positive (J n) (J (T p))
        ((read n n).symm.trans nu) ((read n (T p)).symm.trans nt)
          (fun z=>h (J.injective (z.trans (map_zero _).symm)))).le
  let q := fun z=>1+B z (T z) (T z)
  have qc : ContinuousOn q O := continuousOn_const.add ((bs.clm_apply ts).clm_apply ts)
  let V := O∩q ⁻¹' Ioi (1/2:ℝ)
  have Vo : IsOpen V := qc.isOpen_inter_preimage Oo isOpen_Ioi
  have pV : p∈V := ⟨pO,by change (1/2:ℝ)<1+B p (T p) (T p); linarith only [pos]⟩
  let U := V∩actualFaceReflectLinear ⁻¹' V
  have Uo : IsOpen U := Vo.inter (Vo.preimage actualFaceReflectLinear.continuous)
  have pU : p∈U := by
    refine ⟨pV,?_⟩
    change actualFaceReflectLinear p∈V
    rwa [fixed]
  have turn : MapsTo actualFaceReflectLinear U U := by
    intro z hz
    refine ⟨hz.2,?_⟩
    change actualFaceReflectLinear (actualFaceReflectLinear z)∈V
    rw [actualFaceReflectLinear_involutive]
    exact hz.1
  exact ⟨pos,U,Uo,pU,fun z hz=>hz.1.1,turn,fun z hz=>hz.1.2⟩

#print axioms the_original_signed_finite_metric_and_its_odd_timelike_and_even_stationary_vectors_produce_the_positive_rank_denominator_in_the_same_symmetric_open_room
end
end EMClassification.Tod3.C30RSeatFlux
