import TOD2_NORM_MAXWELL_STRESS_R3
import Mathlib.Tactic.FieldSimp

/-! A pointwise signed orthonormal frame with the prescribed unit
future cut normal. In a flat ambient frame the spatial members
are explicit Lorentz boosts. No smooth square-root frame is required
for the Maxwell/Hamiltonian contraction at a single point. -/
namespace EMClassification
open Set Function Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 3100000

abbrev NormLorentzPair := ℝ×(Fin 3→ℝ)

def normLorentzPair (v w : NormLorentzPair) : ℝ := -v.1*w.1+∑i,v.2 i*w.2 i

def normLorentzBoostTangent (t : ℝ) (z : Fin 3→ℝ) (i : Fin 3) : NormLorentzPair :=
  (z i,fun k=>(if i=k then 1 else 0)+z i*z k/(t+1))

theorem norm_boost_tangent_exact
    (t : ℝ) (z : Fin 3→ℝ) (ht : 0≤t) (unit : -(t^2)+(∑i,(z i)^2)= -1) :
    (∀i,normLorentzPair (t,z) (normLorentzBoostTangent t z i)=0) ∧
    (∀i j,normLorentzPair (normLorentzBoostTangent t z i) (normLorentzBoostTangent t z j)=
      if i=j then 1 else 0) := by
  have ne : t+1≠0 := by positivity
  let d (i k : Fin 3) : ℝ := if i=k then 1 else 0
  have S : ∑i,(z i)^2=t^2-1 := by linarith only [unit]
  have A (i : Fin 3) : ∑k,z k*d i k=z i := by simp [d,mul_ite]
  have B (i j : Fin 3) : ∑k,d i k*d j k=d i j := by simp [d]
  have P (i k : Fin 3) : z k*(z i*z k/(t+1))=(z i/(t+1))*(z k)^2 := by ring
  constructor
  · intro i
    change -t*z i+(∑ k,z k*(d i k+z i*z k/(t+1)))=0
    simp_rw [mul_add,Finset.sum_add_distrib,A,P,←Finset.mul_sum,S]
    field_simp
    ring
  · intro i j
    change -(z i)*z j+(∑k,(d i k+z i*z k/(t+1))*(d j k+z j*z k/(t+1)))=d i j
    have ex (k : Fin 3) :
        (d i k+z i*z k/(t+1))*(d j k+z j*z k/(t+1))=
        d i k*d j k+(z j/(t+1))*(z k*d i k)+(z i/(t+1))*(z k*d j k)+
          ((z i/(t+1))*(z j/(t+1)))*(z k)^2 := by ring
    simp_rw [ex,Finset.sum_add_distrib,←Finset.mul_sum,A,B,S]
    field_simp
    ring

def normLorentzSignedBoostTangent (t : ℝ) (z : Fin 3→ℝ) (i : Fin 3) : NormLorentzPair :=
  let a := normLorentzBoostTangent |t| z i
  (if t<0 then -a.1 else a.1,a.2)

theorem norm_model_adapted_frame (n : NormLorentzPair)
    (unit : normLorentzPair n n= -1) :
    ∃ e : Fin 3→NormLorentzPair,
      (∀i,normLorentzPair n (e i)=0) ∧
      ∀i j,normLorentzPair (e i) (e j)=(if i=j then 1 else 0) := by
  obtain ⟨t,z⟩ := n
  have u : -t^2+(∑ k,(z k)^2)= -1 := by
    change -t*t+(∑k,z k*z k)= -1 at unit
    simpa only [pow_two,neg_mul] using unit
  have U : -|t|^2+(∑ k,(z k)^2)= -1 := by rw [sq_abs];exact u
  obtain ⟨h,g⟩ := norm_boost_tangent_exact |t| z (abs_nonneg _) U
  refine ⟨normLorentzSignedBoostTangent t z,?_,?_⟩
  · intro i
    by_cases ht : t<0
    · have H := h i
      simpa [normLorentzPair,normLorentzSignedBoostTangent,ht,
        abs_of_neg ht] using H
    · simpa [normLorentzSignedBoostTangent,ht,abs_of_nonneg (le_of_not_gt ht)] using h i
  · intro i j
    by_cases ht : t<0
    · simpa [normLorentzPair,normLorentzSignedBoostTangent,ht]
        using g i j
    · simpa [normLorentzSignedBoostTangent,ht] using g i j

end
end EMClassification
#print axioms EMClassification.norm_boost_tangent_exact
#print axioms EMClassification.norm_model_adapted_frame

