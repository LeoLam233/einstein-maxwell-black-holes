import TOD2_NORM_SPATIAL_CHRISTOFFEL
import TOD2_NORM_AF_INVERSE_DERIV_R2
import TOD2_NORM_AF_MATRIX_R5

/-! Read the exact ordinary first/second h and first K partials from
the original fixed AFFalloff assumptions. The constant Kronecker
term is removed before reading derivatives, without strengthening
the original regularity or decay. -/
namespace EMClassification
open Set Function Filter Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 4400000
local notation "E" => SpaceModel

theorem norm_original_end_axis_unit (i : Ix3) : ‖endUnitAxis i‖=1 := by
  have a : ‖endUnitAxis i‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have d (j : Ix3) : endUnitAxis i j=(if i=j then 1 else (0:ℝ)) := rfl
    simp [d,ite_pow]
  exact le_antisymm (le_of_sq_le_sq (by rw [a];norm_num) (by norm_num))
    (le_of_sq_le_sq (by rw [a];norm_num) (norm_nonneg _))

theorem norm_original_ordinary_first_from_iterated
    (f : E→ℝ) (x : E) (i : Ix3) :
    |normCutSpatialPartial f x i|≤‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one,←Real.norm_eq_abs]
  exact ((fderiv ℝ f x).le_opNorm (endUnitAxis i)).trans_eq
    (by rw [norm_original_end_axis_unit,mul_one])

theorem norm_original_ordinary_second_from_iterated
    (f : E→ℝ) (x : E) (i k : Ix3) (h : ContDiffAt ℝ (1+1) f x) :
    |fderiv ℝ (fun y=>normCutSpatialPartial f y i) x (endUnitAxis k)|≤
      ‖iteratedFDeriv ℝ 2 f x‖ := by
  have reg := (h.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
  have N : fderiv ℝ (fun y=>normCutSpatialPartial f y i) x (endUnitAxis k)=
      fderiv ℝ (fderiv ℝ f) x (endUnitAxis k) (endUnitAxis i) := by
    let V := endUnitAxis k
    let W := endUnitAxis i
    have t := (norm_cut_line_derivative (fderiv ℝ f) (A:=V) reg).clm_apply (hasDerivAt_const (0:ℝ) W)
    simp only [map_zero,add_zero] at t
    exact (norm_cut_line_derivative (fun y=>normCutSpatialPartial f y i) (A:=V)
      (reg.clm_apply (differentiableAt_const W))).unique t
  rw [N,←Real.norm_eq_abs,←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  have q := (fderiv ℝ (fderiv ℝ f) x (endUnitAxis k)).le_opNorm (endUnitAxis i)
  rw [norm_original_end_axis_unit,mul_one] at q
  exact q.trans (((fderiv ℝ (fderiv ℝ f) x).le_opNorm (endUnitAxis k)).trans_eq
    (by rw [norm_original_end_axis_unit,mul_one]))

theorem norm_original_first_two_partials_remove_constant
    (f : E→ℝ) (x : E) (c : ℝ) (i k : Ix3) (h : ContDiffAt ℝ (1+1) f x) :
    normCutSpatialPartial (fun y=>f y-c) x i=normCutSpatialPartial f x i ∧
    fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>f z-c) y i) x (endUnitAxis k)=
      fderiv ℝ (fun y=>normCutSpatialPartial f y i) x (endUnitAxis k) := by
  have id (y : E) (h : DifferentiableAt ℝ f y) :
      normCutSpatialPartial (fun z=>f z-c) y i=normCutSpatialPartial f y i := by
    unfold normCutSpatialPartial
    rw [(h.hasFDerivAt.sub_const c).fderiv]
  refine ⟨id x (h.differentiableAt (by decide)),?_⟩
  have ev : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 1 f y :=
    ((h.of_le (by decide : (1:ℕ∞ω)≤1+1)).eventually (by decide))
  have eq : (fun y=>normCutSpatialPartial (fun z=>f z-c) y i)=ᶠ[𝓝 x]
      (fun y=>normCutSpatialPartial f y i) :=
    ev.mono (fun y hy=>id y (hy.differentiableAt (by decide)))
  rw [eq.fderiv_eq]

theorem norm_original_AF_actual_ordinary_words {R α : ℝ} {h K : SpatialCov2}
    (A : AFFalloff R α h K) :
    ∃C>0,∀x:E,R<‖x‖→0<‖x‖→
      (∀i j,ContDiffAt ℝ (1+1) (fun y=>h y i j) x)→
      (∀i j k,|normCutSpatialPartial (fun y=>h y i j) x k|≤ C*‖x‖^(-1-α:ℝ)) ∧
      (∀i j k l,|fderiv ℝ (fun y=>normCutSpatialPartial (fun z=>h z i j) y k) x (endUnitAxis l)|
        ≤ C*‖x‖^(-2-α:ℝ)) ∧
      (∀i j,|K x i j|≤ C*‖x‖^(-1-α:ℝ)) ∧
      (∀i j k,|normCutSpatialPartial (fun y=>K y i j) x k|≤ C*‖x‖^(-2-α:ℝ)) := by
  obtain ⟨C,Cpos,P⟩ := original_AFFalloff_one_coefficient A
  refine ⟨C,Cpos,fun x hx hr reg=>?_⟩
  obtain ⟨U,W⟩ := P x hx hr
  constructor
  · intro i j k
    let c : ℝ := if i=j then 1 else 0
    have eqShift := norm_original_first_two_partials_remove_constant (fun y=>h y i j) x c k k (reg i j)
    rw [←eqShift.1]
    refine (norm_original_ordinary_first_from_iterated (fun y=>h y i j-c) x k).trans ?_
    simpa only [Nat.cast_one,show -α-(1:ℝ)= -1-α by ring] using U i j 1 (by decide)
  constructor
  · intro i j k l
    let c : ℝ := if i=j then 1 else 0
    have eqShift := norm_original_first_two_partials_remove_constant (fun y=>h y i j) x c k l (reg i j)
    rw [←eqShift.2]
    refine (norm_original_ordinary_second_from_iterated (fun y=>h y i j-c) x k l
      ((reg i j).sub contDiffAt_const)).trans ?_
    simpa only [Nat.cast_ofNat,show -α-(2:ℝ)= -2-α by ring] using U i j 2 (by decide)
  constructor
  · intro i j
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero,
      show -(1+α)= -1-α from by ring] using W i j 0 (by decide)
  · intro i j k
    refine (norm_original_ordinary_first_from_iterated (fun y=>K y i j) x k).trans ?_
    simpa only [Nat.cast_one,show -(1+α)-1= -2-α by ring] using W i j 1 (by decide)

end
end EMClassification
#print axioms EMClassification.norm_original_ordinary_second_from_iterated
#print axioms EMClassification.norm_original_AF_actual_ordinary_words

