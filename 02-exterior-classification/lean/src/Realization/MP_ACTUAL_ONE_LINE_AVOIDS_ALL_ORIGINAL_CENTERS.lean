import TOD2_REALIZATION_MP_ACTUAL_TIMELIKE_COMMUNICATION_CHORDS_R4

/-! Original marked MP punctures: choose one actual full Euclidean
line through the given exterior point that misses every puncture.
Its true first coordinate can be made arbitrarily large. -/
namespace EMClassification
open Set
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_mp_actual_original_cartesian_ray_to_any_far_tail
    {k:ℕ} (P:MPCenters k) (x:P.Exterior) (R:ℝ) :
    ∃b:Spatial,R<b 0 ∧ ∀s:ℝ,∀i:Fin k,x.val+s • (b-x.val)≠P.center i := by
  let D:=fun (i:Fin k) (j:Ix3)=>P.center i j-x.val j
  let q:=fun i:Fin k=>D i 1/D i 0
  let A:=∑i:Fin k,|q i|
  let a:=A+1
  let v : Spatial:=fun j=>if j=0 then 1 else if j=1 then a else 0
  have v0 : v 0=1 := rfl
  have v1 : v 1=a := rfl
  have qa (i:Fin k):q i<a:=calc
    q i≤|q i|:=le_abs_self _
    _≤A:=Finset.single_le_sum (f:=fun j:Fin k=>|q j|) (fun j _=>abs_nonneg (q j)) (Finset.mem_univ i)
    _<a:=lt_add_one _
  have L (t:ℝ) (i:Fin k):x.val+t • v≠P.center i := by
    intro e
    have e0:=congrArg (fun z:Spatial=>z 0) e
    have e1:=congrArg (fun z:Spatial=>z 1) e
    change x.val 0+t*v 0=P.center i 0 at e0
    change x.val 1+t*v 1=P.center i 1 at e1
    rw [v0,mul_one] at e0
    rw [v1] at e1
    have t0 : t≠0 := by
      intro T
      have same := e
      rw [T,zero_smul,add_zero] at same
      exact x.property i same
    have d0 : D i 0=t := by unfold D;linarith only [e0]
    have d1 : D i 1=t*a := by unfold D;linarith only [e1]
    have eq : q i=a := by
      unfold q
      rw [d0,d1]
      exact (div_eq_iff t0).mpr (mul_comm _ _)
    exact (ne_of_lt (qa i)) eq
  let T:=max 0 (R-x.val 0)+1
  let b:=x.val+T • v
  have Rb : R<b 0 := by
    change R<x.val 0+T*v 0
    rw [v0,mul_one]
    have h : R-x.val 0≤max 0 (R-x.val 0):=le_max_right _ _
    dsimp only [T]
    linarith only [h]
  refine ⟨b,Rb,fun s i=>?_⟩
  have same : x.val+s • (b-x.val)=x.val+(s*T) • v := by
    unfold b
    rw [add_sub_cancel_left,smul_smul]
  rw [same]
  exact L (s*T) i

end
end EMClassification
#print axioms EMClassification.norm_mp_actual_original_cartesian_ray_to_any_far_tail
