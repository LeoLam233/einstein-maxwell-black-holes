import integration_tod3.SpinActualGalerkinResidualRows
import integration_tod3.SpinActualDiracDivergence
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The physical inverse Gram is uniformly coercive near each
actual frame point. Independence of the original three rows yields
one finite-dimensional anti-Lipschitz constant; continuity of the
same row matrix transports half of that radius to a neighborhood. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory SpinWeak SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

def physicalSpinFrameMap (V : Fin 3→CubePoint→Tangent) (x : CubePoint) : CubeGrad→L[ℝ] CubeGrad :=
  periodGradMatrix (fun i j y=>V j y i) x

theorem physicalSpinFrameMap_axis (V : Fin 3→CubePoint→Tangent)
    (x : CubePoint) (w : CubeGrad) (a : Fin 3) :
    physicalSpinFrameMap V x w a=∑ i,V i x a*w i :=
  periodGradMatrix_coordinate (fun i j y=>V j y i) x w a

theorem physicalSpinFrameMap_injective (V : Fin 3→CubePoint→Tangent)
    (x : CubePoint) (hi : LinearIndependent ℝ (fun i=>V i x)) :
    Injective (physicalSpinFrameMap V x) := by
  intro u v P
  have E₀ : physicalSpinFrameMap V x (u-v)=0 := by rw [map_sub,P,sub_self]
  have F : ∑ i,((u-v) i)•V i x=0 := by
    funext j
    change (∑ i,((u-v) i)•V i x) j=0
    have J := congrArg (fun w : CubeGrad=>w j) E₀
    change physicalSpinFrameMap V x (u-v) j=(0:ℝ) at J
    rw [physicalSpinFrameMap_axis] at J
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using J
  have Q := (Fintype.linearIndependent_iff.mp hi) (fun i=>(u-v) i) F
  apply sub_eq_zero.mp
  ext i
  exact Q i

set_option maxHeartbeats 800000 in
theorem writtenSpinInverseGram_energy_exact (V : Fin 3→CubePoint→Tangent)
    (x : CubePoint) (v : Fin 3→ℝ) :
    writtenEllipticEnergy (fun i j=>writtenSpinInverseGram V i j x) v =
      ‖physicalSpinFrameMap V x (WithLp.toLp 2 v)‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [physicalSpinFrameMap_axis,writtenEllipticEnergy,writtenSpinInverseGram,dot]
  simp [Fin.sum_univ_succ,pow_two]
  ring

theorem actual_local_inverseGram_coercivity (V : Fin 3→CubePoint→Tangent)
    (hV : ∀ i j,Continuous (fun x=>V i x j)) (x : CubePoint)
    (hi : LinearIndependent ℝ (fun i=>V i x)) :
    ∃ Ω : Opens CubePoint,x∈Ω ∧ ∃ κ>0,∀ y∈Ω,∀ v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>writtenSpinInverseGram V i j y) v := by
  let L := physicalSpinFrameMap V
  have hL : Continuous L := periodGradMatrix_continuous _ (fun i j=>hV j i)
  obtain ⟨K,K₀,k⟩ := (L x).toLinearMap.injective_iff_antilipschitz.mp (physicalSpinFrameMap_injective V x hi)
  have k₀ : 0<(K:ℝ) := by exact_mod_cast K₀
  let δ := (2*(K:ℝ))⁻¹
  have pδ : 0<δ := inv_pos.mpr (mul_pos two_pos k₀)
  let Ω : Opens CubePoint := ⟨{y | ‖L y-L x‖<δ},
    isOpen_lt ((hL.sub continuous_const).norm) continuous_const⟩
  have hx : x∈Ω := by
    change ‖L x-L x‖<δ
    rw [sub_self,norm_zero]
    exact pδ
  refine ⟨Ω,hx,δ^2,sq_pos_of_pos pδ,fun y hy v=>?_⟩
  let u : CubeGrad := WithLp.toLp 2 v
  have hy' : ‖L y-L x‖≤δ := le_of_lt hy
  have base : ‖u‖≤(K:ℝ)*‖L x u‖ :=
    ZeroHomClass.bound_of_antilipschitz (L x).toLinearMap k u
  have lose : ‖(L x-L y) u‖≤δ*‖u‖ := by
    apply ((L x-L y).le_opNorm u).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hy' (norm_nonneg _)
  have tr : ‖L x u‖≤‖L y u‖+δ*‖u‖ := by
    have A : L x u=L y u+(L x-L y) u := by
      change L x u=L y u+(L x u-L y u)
      abel
    conv_lhs => rw [A]
    exact (norm_add_le _ _).trans (add_le_add le_rfl lose)
  have V₀ := base.trans (mul_le_mul_of_nonneg_left tr k₀.le)
  have pK : (K:ℝ)*δ=1/2 := by
    unfold δ
    field_simp [k₀.ne']
  have vL : δ*‖u‖≤‖L y u‖ := by
    apply (le_of_mul_le_mul_left _ k₀)
    rw [←mul_assoc,pK]
    nlinarith only [V₀,norm_nonneg u,show (K:ℝ)*(‖L y u‖+δ*‖u‖)=
        (K:ℝ)*‖L y u‖+1/2*‖u‖ by rw [mul_add,←mul_assoc,pK]]
  rw [writtenSpinInverseGram_energy_exact,←show ‖u‖^2=writtenEllipticNorm v from
    EuclideanSpace.real_norm_sq_eq u,←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg pδ.le (norm_nonneg _)) vL 2

#print axioms physicalSpinFrameMap_injective
#print axioms writtenSpinInverseGram_energy_exact
#print axioms actual_local_inverseGram_coercivity
end
end EMClassification.Tod3.SpinClifford
