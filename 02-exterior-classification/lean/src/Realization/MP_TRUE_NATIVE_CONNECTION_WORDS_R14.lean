import TOD2_REALIZATION_MP_TRUE_NATIVE_CHRISTOFFEL_R13

/-! Differentiate the actual static connection along all
native coordinate directions. The only nonlinear slot
a=H⁻⁴ is differentiated with the physical rate -4 a dlog H. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators Topology ContDiff
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 4350000
local notation "V" => SpaceTimeModel

theorem norm_MP_actual_static_connection_first_word_from_native_fields
    (a:V→ℝ) (u:V→MPIndex→ℝ) (w:Matrix MPIndex MPIndex ℝ) (x:V)
    (ra:DifferentiableAt ℝ a x) (ru:∀i,DifferentiableAt ℝ (fun y=>u y i) x)
    (da:∀s:Ix4,chartPartial a x s=Fin.cases 0 (fun i:MPIndex=> -4*a x*u x i) s)
    (du:∀s:Ix4,∀i:MPIndex,chartPartial (fun y=>u y i) x s=Fin.cases 0 (fun j:MPIndex=>w j i) s) :
    ∀s k i j:Ix4,chartPartial (fun y=>mpStaticFullGamma (a y) (u y) k i j) x s=
      mpStaticFullGammaWord (a x) (u x) w s k i j := by
  have d0 (s:Ix4) : chartPartial (fun _ : V=>(0:ℝ)) x s=0 := by
    unfold chartPartial
    exact congrArg (fun P:V→L[ℝ]ℝ=>P (eAxis s)) (hasFDerivAt_const (0:ℝ) x).fderiv
  have neg (g:V→ℝ) (r:DifferentiableAt ℝ g x) (s:Ix4) :
      chartPartial (fun y=> -g y) x s= -chartPartial g x s := by
    unfold chartPartial
    have d : HasFDerivAt (fun y=> -g y) (-(fderiv ℝ g x)) x := r.hasFDerivAt.neg
    rw [d.fderiv]
    rfl
  have prod (g h:V→ℝ) (rg:DifferentiableAt ℝ g x) (rh:DifferentiableAt ℝ h x) (s:Ix4) :
      chartPartial (fun y=>g y*h y) x s=chartPartial g x s*h x+g x*chartPartial h x s := by
    have e := congrArg (fun D:V→L[ℝ]ℝ=>D (eAxis s)) (fderiv_fun_mul rg rh)
    simpa [chartPartial,smul_eq_mul,mul_comm,add_comm] using e
  have spatial (s:Ix4) (k i j:MPIndex) :
      chartPartial (fun y=>mpStaticConformalGamma (u y) k i j) x s=
        Fin.cases 0 (fun l:MPIndex=>mpStaticConformalGammaD w l k i j) s := by
    have F := (((ru i).hasFDerivAt.mul_const (mpStaticDelta k j)).add
      ((ru j).hasFDerivAt.mul_const (mpStaticDelta k i))).sub
      ((ru k).hasFDerivAt.mul_const (mpStaticDelta i j))
    have f : chartPartial (fun y=>mpStaticConformalGamma (u y) k i j) x s=
        chartPartial (fun y=>u y i) x s*mpStaticDelta k j+
          chartPartial (fun y=>u y j) x s*mpStaticDelta k i-
          chartPartial (fun y=>u y k) x s*mpStaticDelta i j := by
      have e := congrArg (fun D:V→L[ℝ]ℝ=>D (eAxis s)) F.fderiv
      unfold chartPartial
      change (fderiv ℝ (((fun y=>u y i*mpStaticDelta k j)+(fun y=>u y j*mpStaticDelta k i))-
        (fun y=>u y k*mpStaticDelta i j)) x) (eAxis s)=_
      simpa [smul_eq_mul,mul_comm] using e
    rw [f,du,du,du]
    refine Fin.cases ?_ (fun q=>?_) s
    · simp
    · rfl
  have low (s:Ix4) (k:MPIndex) :
      chartPartial (fun y=> -(a y)*u y k) x s=
        Fin.cases 0 (fun j:MPIndex=>a x*(4*u x j*u x k-w j k)) s := by
    rw [prod (fun y=> -a y) (fun y=>u y k) ra.neg (ru k) s,neg a ra s,da,du]
    refine Fin.cases ?_ (fun q=>?_) s
    · simp
    · change -(-4*a x*u x q)*u x k+(-a x)*w q k=a x*(4*u x q*u x k-w q k)
      ring
  intro s k i j
  refine Fin.cases ?_ (fun k=>?_) k <;>
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · change chartPartial (fun _ : V=>(0:ℝ)) x s=Fin.cases 0 (fun _ :MPIndex=>(0:ℝ)) s
    rw [d0]
    exact (Fin.cases rfl (fun _=>rfl) s)
  · change chartPartial (fun y=> -u y j) x s=Fin.cases 0 (fun q:MPIndex=> -w q j) s
    rw [neg _ (ru j),du]
    exact Fin.cases (by simp) (fun _=>rfl) s
  · change chartPartial (fun y=> -u y i) x s=Fin.cases 0 (fun q:MPIndex=> -w q i) s
    rw [neg _ (ru i),du]
    exact Fin.cases (by simp) (fun _=>rfl) s
  · change chartPartial (fun _ : V=>(0:ℝ)) x s=Fin.cases 0 (fun _ :MPIndex=>(0:ℝ)) s
    rw [d0]
    exact Fin.cases rfl (fun _=>rfl) s
  · exact low s k
  · change chartPartial (fun _ : V=>(0:ℝ)) x s=Fin.cases 0 (fun _ :MPIndex=>(0:ℝ)) s
    rw [d0]
    exact Fin.cases rfl (fun _=>rfl) s
  · change chartPartial (fun _ : V=>(0:ℝ)) x s=Fin.cases 0 (fun _ :MPIndex=>(0:ℝ)) s
    rw [d0]
    exact Fin.cases rfl (fun _=>rfl) s
  · exact spatial s k i j

end
end EMClassification
#print axioms EMClassification.norm_MP_actual_static_connection_first_word_from_native_fields
