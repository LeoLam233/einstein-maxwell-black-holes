import TOD2_REALIZATION_MP_ACTUAL_CONFORMAL_RICCI_CORE_R4
import Mathlib.Tactic.FinCases

/-! Exact four-dimensional curvature budget in the static
MP Cartesian frame. a=H^-4, u=dlog H and w=∂u. The
connection and ordinary differentiated connection retain all
time-space entries needed by the full Einstein equation. -/
namespace EMClassification
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4200000

@[local simp] theorem norm_MP_static4_cases_1 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (1:Fin 4)=f 0 := rfl
@[local simp] theorem norm_MP_static4_cases_2 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (2:Fin 4)=f 1 := rfl
@[local simp] theorem norm_MP_static4_cases_3 {α:Type*} (a:α) (f:Fin 3→α) :
    Fin.cases a f (3:Fin 4)=f 2 := rfl

def mpStaticFullGamma (a:ℝ) (u:MPIndex→ℝ) (k i j:Fin 4) : ℝ :=
  Fin.cases
    (Fin.cases (Fin.cases 0 (fun j:MPIndex=> -u j) j)
      (fun i:MPIndex=>Fin.cases (-u i) 0 j) i)
    (fun k:MPIndex=>Fin.cases (Fin.cases (-a*u k) 0 j)
      (fun i:MPIndex=>Fin.cases 0 (fun j=>mpStaticConformalGamma u k i j) j) i) k

def mpStaticFullGammaWord (a:ℝ) (u:MPIndex→ℝ) (w:Matrix MPIndex MPIndex ℝ)
    (s k i j:Fin 4) : ℝ :=
  Fin.cases 0 (fun z:MPIndex=>Fin.cases
    (Fin.cases (Fin.cases 0 (fun j:MPIndex=> -w z j) j)
      (fun i:MPIndex=>Fin.cases (-w z i) 0 j) i)
    (fun k:MPIndex=>Fin.cases (Fin.cases (a*(4*u z*u k-w z k)) 0 j)
      (fun i:MPIndex=>Fin.cases 0 (fun j=>mpStaticConformalGammaD w z k i j) j) i) k) s

def mpStaticFullNativeRicci (a:ℝ) (u:MPIndex→ℝ) (w:Matrix MPIndex MPIndex ℝ)
    (i j:Fin 4) : ℝ :=
  (∑k:Fin 4,(mpStaticFullGammaWord a u w k k i j-mpStaticFullGammaWord a u w j k i k))+
    ∑k:Fin 4,∑l:Fin 4,
      (mpStaticFullGamma a u k k l*mpStaticFullGamma a u l i j-
        mpStaticFullGamma a u k j l*mpStaticFullGamma a u l i k)

theorem norm_MP_full_native_static_Ricci_block
    (a:ℝ) (u:MPIndex→ℝ) (w:Matrix MPIndex MPIndex ℝ) (i j:Fin 4)
    (sym:∀i j,w i j=w j i) :
    mpStaticFullNativeRicci a u w i j=
      Fin.cases (Fin.cases (-a*(∑k:MPIndex,w k k)) 0 j)
        (fun i:MPIndex=>Fin.cases 0
          (fun j=>mpStaticConformalSpatialRicci u w i j-mpStaticLapseHessianOverLapse u w i j) j) i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [mpStaticFullNativeRicci,mpStaticFullGammaWord,mpStaticFullGamma,
      mpStaticConformalSpatialRicci,mpStaticLapseHessianOverLapse,mpStaticConformalGamma,
      mpStaticConformalGammaD,mpStaticDelta,Fin.sum_univ_succ,sym 1 0,sym 2 0,sym 2 1]
  all_goals ring

theorem norm_MP_full_native_log_harmonic_Ricci
    (a:ℝ) (u:MPIndex→ℝ) (w:Matrix MPIndex MPIndex ℝ)
    (sym:∀i j,w i j=w j i) (harmonic:(∑k:MPIndex,w k k)+(∑k:MPIndex,(u k)^2)=0)
    (i j:Fin 4) :
    mpStaticFullNativeRicci a u w i j=
      Fin.cases (Fin.cases (a*(∑k:MPIndex,(u k)^2)) 0 j)
        (fun i:MPIndex=>Fin.cases 0
          (fun j=> -2*u i*u j+mpStaticDelta i j*(∑k:MPIndex,(u k)^2)) j) i := by
  obtain ⟨S,_⟩ := norm_MP_actual_static_Einstein_and_lapse_from_exact_log_harmonic u w sym harmonic
  have wS : (∑k:MPIndex,w k k)= -(∑k:MPIndex,(u k)^2) := by linarith only [harmonic]
  rw [norm_MP_full_native_static_Ricci_block a u w i j sym,wS]
  rw [show (-a) * (-(∑k:MPIndex,u k^2))=a*(∑k:MPIndex,u k^2) by ring]
  refine Fin.cases ?_ (fun a=>?_) i
  · rfl
  · refine Fin.cases ?_ (fun b=>?_) j
    · rfl
    · exact S a b

end
end EMClassification
#print axioms EMClassification.norm_MP_full_native_static_Ricci_block
#print axioms EMClassification.norm_MP_full_native_log_harmonic_Ricci
