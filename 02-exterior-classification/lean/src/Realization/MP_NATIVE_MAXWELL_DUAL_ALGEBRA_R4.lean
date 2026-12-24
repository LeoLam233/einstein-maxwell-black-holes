import TOD2_REALIZATION_MP_ACTUAL_NATIVE_MODEL_SLOTS_R3
import TOD4_LEVI_TABLE_R3

/-! The native Hodge dual of the true static Maxwell field
is exactly the spatial Euclidean flux of dH. The two time
orientations cannot change its closedness. -/
namespace EMClassification
open Matrix Tod4 Tod4.LeviTable
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 4100000
local notation "V" => SpaceTimeModel

@[local simp] theorem norm_mpFlux_finCasesOne {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (1:Fin 4)=f 0 := rfl
@[local simp] theorem norm_mpFlux_finCasesTwo {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (2:Fin 4)=f 1 := rfl
@[local simp] theorem norm_mpFlux_finCasesThree {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (3:Fin 4)=f 2 := rfl

def mpStaticFluxNativeDual (u:Fin 3→ℝ) : FourMatrix :=
  fun i j=> -(∑k:Fin 3,leviCivita i j 0 k.succ*u k)

theorem norm_MP_native_hodge_exact_flux_from_same_metric
    (G F:Cov2) (z:V) (H:ℝ) (h:H≠0) (u:Fin 3→ℝ)
    (g:G z=mpStaticNativeMetric H) (f:F z=mpStaticNativeFaraday H u) :
    hodgeTwo G F z=mpStaticFluxNativeDual u := by
  have raw : Real.sqrt (-(G z).det) • raiseTwo G F z=mpNativeWeightedRaised H u := by
    unfold mpNativeWeightedRaised
    rw [show raiseTwo G F z=(G z)⁻¹*(F z)*((G z)⁻¹)ᵀ by
      ext i j
      simp only [raiseTwo,Matrix.mul_apply,Matrix.transpose_apply]
      symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      ring,g,f]
  have weighted : ∀i j:Ix4,Real.sqrt (-(G z).det)*raiseTwo G F z i j=mpStaticGradientTwo u i j := by
    intro i j
    have t := congrArg (fun A:FourMatrix=>A i j)
      (raw.trans (norm_MP_actual_raised_volume_density_is_dH H h u))
    exact t
  ext i j
  have e (a b:Ix4) : leviCivita i j a b*Real.sqrt (-(G z).det)*raiseTwo G F z a b=
      leviCivita i j a b*mpStaticGradientTwo u a b := by
    rw [mul_assoc,weighted]
  unfold hodgeTwo
  calc
    _=(∑a:Ix4,∑b:Ix4,leviCivita i j a b*Real.sqrt (-(G z).det)*raiseTwo G F z a b)/2 := by
      calc
        _=Real.sqrt (-(G z).det)*(∑a:Ix4,∑b:Ix4,leviCivita i j a b*raiseTwo G F z a b)/2 := by ring
        _=_ := by
          congr 1
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
    _=(∑a:Ix4,∑b:Ix4,leviCivita i j a b*mpStaticGradientTwo u a b)/2 := by simp_rw [e]
    _=mpStaticFluxNativeDual u i j := by
      fin_cases i <;> fin_cases j <;>
        norm_num [mpStaticFluxNativeDual,mpStaticGradientTwo,Fin.sum_univ_succ,Fin.succ_zero_eq_one,
          eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,eps0123,eps0132,eps0213,eps0231,
          eps0312,eps0321,eps1023,eps1032,eps1203,eps1230,eps1302,eps1320,eps2013,eps2031,
          eps2103,eps2130,eps2301,eps2310,eps3012,eps3021,eps3102,eps3120,eps3201,eps3210]
 

theorem norm_MP_native_flux_cyclic_harmonic
    (D:Ix4→Fin 3→ℝ) (stat:∀k,D 0 k=0)
    (harmonic:(∑k:Fin 3,D k.succ k)=0) (i j k:Ix4) :
    mpStaticFluxNativeDual (D i) j k + mpStaticFluxNativeDual (D j) k i +
      mpStaticFluxNativeDual (D k) i j=0 := by
  have h := harmonic
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change D 1 0+(D 2 1+D 3 2)=0 at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [mpStaticFluxNativeDual,Fin.sum_univ_succ,Fin.succ_zero_eq_one,stat,
      eps_eq01,eps_eq02,eps_eq03,eps_eq12,eps_eq13,eps_eq23,eps0123,eps0132,eps0213,eps0231,
      eps0312,eps0321,eps1023,eps1032,eps1203,eps1230,eps1302,eps1320,eps2013,eps2031,
      eps2103,eps2130,eps2301,eps2310,eps3012,eps3021,eps3102,eps3120,eps3201,eps3210]
  all_goals first | exact h | linarith only [h]

end
end EMClassification
#print axioms EMClassification.norm_MP_native_hodge_exact_flux_from_same_metric
#print axioms EMClassification.norm_MP_native_flux_cyclic_harmonic
