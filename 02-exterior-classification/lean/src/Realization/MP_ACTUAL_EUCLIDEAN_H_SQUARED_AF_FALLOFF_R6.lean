import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! True full Frechet bounds for the conformal spatial deviation,
with both derivative levels on the same far Euclidean chart. -/
namespace EMClassification.MPCenters
open Set Function ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
variable {k:ℕ}

theorem mp_actual_same_euclidean_harmonic_square_weighted
    (P:MPCenters k) (n:ℕ) :
    let R:=P.mpActualEuclideanTailThreshold
    let H:=P.mpActualSameEuclideanHarmonicDeviation
    ∃C>0,∀x:SpaceModel,R<‖x‖→
      ‖iteratedFDeriv ℝ n (fun y=>H y*H y) x‖≤C/‖x‖^(n+2) := by
  intro R H
  obtain ⟨_,S,FF⟩ := mp_actual_Euclidean_harmonic_deviation_far_bounds_all_words P
  choose d d0 Dh using FF
  let U:Set SpaceModel:={x|R<‖x‖}
  have Uo : IsOpen U:=isOpen_lt continuous_const continuous_norm
  let W:=∑i∈Finset.range (n+1),(n.choose i:ℝ)*d i*d (n-i)
  have W0 : 0≤W:=Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (d0 i).le) (d0 (n-i)).le)
  refine ⟨W+1,by linarith only [W0],fun x X=>?_⟩
  have X0 : 0<‖x‖:=(mp_actual_Euclidean_harmonic_deviation_far_bounds_all_words P).1.trans X
  have XU:x∈U:=X
  have SH : ContDiffAt ℝ ∞ H x:=S.contDiffAt (Uo.mem_nhds XU)
  have Wd (i:ℕ) : iteratedFDerivWithin ℝ i H U x=iteratedFDeriv ℝ i H x :=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (SH.of_le (by simp)) XU
  have Wab : iteratedFDerivWithin ℝ n (fun y=>H y*H y) U x=
      iteratedFDeriv ℝ n (fun y=>H y*H y) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn ((SH.mul SH).of_le (by simp)) XU
  have B := norm_iteratedFDerivWithin_mul_le S S Uo.uniqueDiffOn XU
    (show (n:ℕ∞ω)≤∞ by simp)
  rw [Wab] at B
  refine B.trans ?_
  calc
    _≤∑i∈Finset.range (n+1),((n.choose i:ℝ)*d i*d (n-i))/‖x‖^(n+2) := by
      apply Finset.sum_le_sum
      intro i I
      rw [Wd i,Wd (n-i)]
      have iN : i≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp I)
      have A := Dh i x X
      have C := Dh (n-i) x X
      have K : (i+1)+((n-i)+1)=n+2:=by omega
      calc
        _≤((n.choose i:ℝ)*(d i/‖x‖^(i+1)))*(d (n-i)/‖x‖^((n-i)+1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left A (by positivity)) C (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (d0 i).le (pow_nonneg X0.le _)))
        _=((n.choose i:ℝ)*d i*d (n-i))/‖x‖^(n+2) := by
          rw [←K,pow_add]
          ring
    _=W/‖x‖^(n+2):=by rw [Finset.sum_div]
    _≤(W+1)/‖x‖^(n+2):=div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg X0.le _)

theorem mp_actual_same_euclidean_ambient_conformal_deviation_is_O₂
    (P:MPCenters k) :
    let R:=max 1 P.mpActualEuclideanTailThreshold
    DerivativeFalloff R 1 2 (fun x:SpaceModel=>(P.actualMPAmbientH (WithLp.ofLp x))^2-1) := by
  intro R
  let H:=P.mpActualSameEuclideanHarmonicDeviation
  obtain ⟨_,S,FF⟩ := mp_actual_Euclidean_harmonic_deviation_far_bounds_all_words P
  choose D D0 E using (fun n:Fin 3=>FF n.val)
  choose b b0 bE using (fun n:Fin 3=>mp_actual_same_euclidean_harmonic_square_weighted P n.val)
  let C:=1+∑i:Fin 3,(2*D i+b i)
  have C0:0<C:=by
    have P0 : 0≤∑i:Fin 3,(2*D i+b i):=Finset.sum_nonneg (fun i _=>add_nonneg (mul_nonneg (by norm_num) (D0 i).le) (b0 i).le)
    linarith only [P0]
  refine ⟨C,C0,fun x X n N=>?_⟩
  let i:Fin 3:=⟨n,by omega⟩
  have T : P.mpActualEuclideanTailThreshold<‖x‖:=(le_max_right _ _).trans_lt X
  have X1:1<‖x‖:=(le_max_left _ _).trans_lt X
  have U : IsOpen {x:SpaceModel|P.mpActualEuclideanTailThreshold<‖x‖}:=
    isOpen_lt continuous_const continuous_norm
  have h:ContDiffAt ℝ n H x:=(S.contDiffAt (U.mem_nhds T)).of_le (by simp)
  have r : (fun x:SpaceModel=>(P.actualMPAmbientH (WithLp.ofLp x))^2-1)=
      (fun x:SpaceModel=>2*H x)+(fun x:SpaceModel=>H x*H x) := by
    funext y
    rw [mp_actual_Euclidean_label_exactly_reads_same_original_harmonic P y]
    change (1+H y)^2-1=2*H y+H y*H y
    ring
  have A := iteratedFDeriv_add_apply (contDiffAt_const.mul h : ContDiffAt ℝ n (fun x=>2*H x) x) (h.mul h)
  have B := iteratedFDeriv_const_smul_apply' (a:=(2:ℝ)) h
  have B' : iteratedFDeriv ℝ n (fun x=>2*H x) x=(2:ℝ) • iteratedFDeriv ℝ n H x:=B
  rw [r,A,B']
  have CC : 2*D i+b i≤C := by
    have M := Finset.single_le_sum (f:=fun i:Fin 3=>2*D i+b i)
      (fun i _=>add_nonneg (mul_nonneg (by norm_num) (D0 i).le) (b0 i).le) (Finset.mem_univ i)
    dsimp only [C]
    linarith only [M]
  have P0:0<‖x‖:=zero_lt_one.trans X1
  have Q : ‖x‖^(n+1)≤‖x‖^(n+2) := by exact pow_le_pow_right₀ X1.le (by omega)
  have RHS : ‖x‖ ^ (-(1:ℝ)-(n:ℝ))=(‖x‖^(n+1))⁻¹ := by
    rw [show -(1:ℝ)-(n:ℝ)=-((n+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg P0.le,Real.rpow_natCast]
  calc
    _≤‖(2:ℝ) • iteratedFDeriv ℝ n H x‖+‖iteratedFDeriv ℝ n (fun y=>H y*H y) x‖:=norm_add_le _ _
    _≤2*(D i/‖x‖^(n+1))+b i/‖x‖^(n+2):=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (E i x T) (by norm_num)) (bE i x T)
    _≤2*(D i/‖x‖^(n+1))+b i/‖x‖^(n+1):=
      add_le_add_right (div_le_div_of_nonneg_left (b0 i).le (pow_pos P0 _) Q) _
    _=(2*D i+b i)/‖x‖^(n+1):=by ring
    _≤C*‖x‖ ^ (-(1:ℝ)-(n:ℝ)):=by
      rw [RHS,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_right CC (pow_nonneg P0.le _)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_euclidean_harmonic_square_weighted
#print axioms EMClassification.MPCenters.mp_actual_same_euclidean_ambient_conformal_deviation_is_O₂
