import TOD2_REALIZATION_ACTUAL_PHYSICAL_CLOCK_CAUSAL_ROOT_BARRIER_R4
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_UNIFORM_RADIAL_RATE_R4

/-! The true fixed-sign KN collar excludes the wrong-direction
crossing for the same written causal arc, both simple and double
roots. The global exterior selection will use precisely these two
one-sided reachability facts. -/
namespace EMClassification.KNConverse
open Set ConverseCut
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_signed_collar_arc_preserves_root_side
    (P:Parameters) (ε:ℝ) (E:ε^2=1)
    (a b:ℝ) (ab:a≤b) (r w:ℝ→ℝ) (n:ℝ→Fin 3→ℝ) (v:ℝ→KNModelVelocity)
    (Rc:ContinuousOn r (Icc a b)) (Wc:ContinuousOn w (Icc a b))
    (dR:∀s∈Ioo a b,HasDerivAt r (v s).1.2 s) (dW:∀s∈Ioo a b,HasDerivAt w (v s).1.1 s)
    (R:∀s∈Ioo a b,3*P.M/4<r s ∧ r s≤outer P+1)
    (N:∀s∈Ioo a b,n s 0^2+n s 1^2=1-n s 2^2)
    (F:∀s∈Ioo a b,0<(v s).1.1-ε*(v s).1.2)
    (C:∀s∈Ioo a b,
      wholeSphereKNSignedCollarMetric (radialA P (r s)) P.spin (radialDelta P (r s)) ε (n s) (v s) (v s)≤0) :
    (ε*(r a-outer P)≤0→ε*(r b-outer P)≤0) ∧
    (ε*(r a-outer P)<0→ε*(r b-outer P)<0) := by
  let y:=fun s=>ε*(r s-outer P)
  let τ:=fun s=>w s-ε*r s
  let dy:=fun s=>ε*(v s).1.2
  let dt:=fun s=>(v s).1.1-ε*(v s).1.2
  have εA : |ε|=1 := by
    have h : |ε|^2=1 := (sq_abs ε).trans E
    have G : (|ε|-1)*(|ε|+1)=0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp G).resolve_right (by linarith only [abs_nonneg ε]))
  have Cy : ContinuousOn y (Icc a b) := continuousOn_const.mul (Rc.sub continuousOn_const)
  have Ct : ContinuousOn τ (Icc a b) := Wc.sub (continuousOn_const.mul Rc)
  have Dy (s:ℝ) (S:s∈Ioo a b) : HasDerivAt y (dy s) s :=
    ((dR s S).sub_const (outer P)).const_mul ε
  have Dt (s:ℝ) (S:s∈Ioo a b) : HasDerivAt τ (dt s) s :=
    (dW s S).sub ((dR s S).const_mul ε)
  have H (s:ℝ) (S:s∈Ioo a b) : dy s≤knActualCollarPhysicalRadialRate P * |y s| * dt s := by
    change ε*(v s).1.2≤knActualCollarPhysicalRadialRate P * |ε*(r s-outer P)| * ((v s).1.1-ε*(v s).1.2)
    rw [abs_mul,εA,one_mul]
    exact (kn_actual_whole_sphere_uniform_causal_RADIAL_rate P ε (r s) E (R s S).1
      (R s S).2 (n s) (N s S) (v s) (F s S) (C s S)).2
  exact ⟨actual_root_forward_nonpositive_from_physical_clock y τ dy dt a b _ ab Cy Ct Dy Dt H,
    actual_root_forward_strict_negative_from_physical_clock y τ dy dt a b _ ab Cy Ct Dy Dt H⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_collar_arc_preserves_root_side
