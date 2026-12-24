import TOD2_CORNER_GNC_ACTUAL_MAXWELL_RAW_Y_TRANSPORT_R3
import TOD2_CORNER_GNC_ACTUAL_FIXED_STAR_PERIODIC_RAW_MAXWELL
import TOD2_CORNER_GNC_ACTUAL_COMPLEX_TIME_ORBIT_DOT_DERIVATIVES
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_GAMMA_ONE_MORE_JET_R3
import TOD2_CORNER_GNC_ACTUAL_MAXWELL_Y_NATIVE_REMAINDER

/-! Exact Maxwell induction event in one lifted, periodic, already
Gaussian-null chart. The old Maxwell potential is not changed.
The ordinary order of the ingoing screen Y is one, independently
of its lower *time* vanishing. The two unknowns disappear together. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_zero_screen_time_derivative_makes_fixed_axis_metric
    (O:Set SpaceTimeModel) (o:IsOpen O) (p:SpaceTimeModel→ℝ) (n:ℕ)
    (P:gncActualTimeFlatOrder O (n+1) p) (x:SpaceTimeModel)
    (X:∀t:ℝ,x+t • eAxis 0∈O) (R:∀t:ℝ,axisRead 1 (x+t • eAxis 0)=0) :
    ∀t:ℝ,p (x+t • eAxis 0)=p x := by
  let u:=fun t:ℝ=>p (x+t • eAxis 0)
  have D (t:ℝ) : HasDerivAt u 0 t := by
    have E := gnc_actual_real_time_axis_derivative p O o P.1 x t (X t)
    have H := P.2 _ (X t) (R t) 0 (Nat.zero_lt_succ n)
    change gncActualTimePartial p (x+t • eAxis 0)=0 at H
    exact H ▸ E
  have H := is_const_of_deriv_eq_zero (f:=u) (fun t=>(D t).differentiableAt) (fun t=>(D t).deriv)
  intro t
  simpa only [u,zero_smul,add_zero] using H t 0

theorem gnc_actual_Y_transport_time_order_and_first_word
    (A J Y L:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (κ:ℝ)
    (At:gncActualTimeFlatOrder O (n+1) A)
    (Jt:gncActualTimeFlatOrder O n J) (Lt:gncActualTimeFlatOrder O (n+2) L)
    (A0:gncRealSheetVanishBelow O A 1)
    (L0:gncRealSheetVanishBelow O L 1)
    (same:∀z∈O,Y z=A z+(axisRead 1 z*(κ*J z)+L z)) :
    gncActualTimeFlatOrder O (n+1) Y ∧ gncRealSheetVanishBelow O Y 1 := by
  let rJ := fun z=>axisRead 1 z*(κ*J z)
  have T : gncActualTimeFlatOrder O (n+1) rJ :=
    gnc_actual_time_flat_radial_factor O o n _
      (gnc_actual_time_flat_mul _ _ O o n (gnc_actual_time_flat_const O n κ) Jt)
  have L' := gnc_actual_time_flat_weakens L O (n+1) (n+2) (by omega) Lt
  have W := gnc_actual_time_flat_add _ _ O o (n+1) At
    (gnc_actual_time_flat_add _ _ O o (n+1) T L')
  refine ⟨⟨W.1.congr same,?_⟩,?_⟩
  · intro x hx r k K
    change gncActualDotJet k Y x=0
    rw [gnc_actual_dot_jet_congr Y _ O o same k x hx]
    exact W.2 x hx r k K
  · intro x hx r k K
    have E : k=0 := by omega
    subst k
    change Y x=0
    have Az:=A0 x hx r 0 (by norm_num)
    have Lz:=L0 x hx r 0 (by norm_num)
    change A x=0 at Az
    change L x=0 at Lz
    rw [same x hx,r,Az,Lz]
    ring

set_option maxHeartbeats 1450000 in
theorem gnc_actual_periodic_physical_Maxwell_first_unknown_zero
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (P κ:ℝ) (P0:0<P)
    (p q s:SpaceTimeModel→ℝ)
    (pT:gncActualTimeFlatOrder O (n+1) p) (qT:gncActualTimeFlatOrder O (n+1) q)
    (sT:gncActualTimeFlatOrder O (n+1) s)
    (det0:∀x∈O,0<gncScreenDet (p x) (q x) (s x))
    (a:Fin 2→Ix4) (ar:∀i,a i≠1)
    (X J Y E L:SpaceTimeModel→Fin 2→ℂ)
    (XT:∀ i,gncActualTimeFlatOrder O (n+1) (fun z=>(X z i).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(X z i).im))
    (JT:∀ i,gncActualTimeFlatOrder O n (fun z=>(J z i).re) ∧
      gncActualTimeFlatOrder O n (fun z=>(J z i).im))
    (ET:∀ i,gncActualTimeFlatOrder O (n+1) (fun z=>(E z i).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(E z i).im))
    (LT:∀ i,gncActualTimeFlatOrder O (n+2) (fun z=>(L z i).re) ∧
      gncActualTimeFlatOrder O (n+2) (fun z=>(L z i).im))
    (X0:∀ z∈O,axisRead 1 z=0→∀ i,X z i=0)
    (L0:∀ z∈O,axisRead 1 z=0→∀ i,L z i=0)
    (ji:∀z∈O,gncNullCutComplexStar (p z) (q z) (s z) (J z)=Complex.I • J z)
    (yi:∀z∈O,gncNullCutComplexStar (p z) (q z) (s z) (Y z)=(-Complex.I) • Y z)
    (period:∀z∈O,J (z+P • eAxis 0)=J z)
    (closedR:∀z∈O,∀ i,chartPartial (fun w=>(X w i).re) z 1=
      gncActualTimePartial (fun w=>(J w i).re) z+chartPartial (fun w=>(E w i).re) z (a i))
    (closedI:∀z∈O,∀ i,chartPartial (fun w=>(X w i).im) z 1=
      gncActualTimePartial (fun w=>(J w i).im) z+chartPartial (fun w=>(E w i).im) z (a i))
    (same:∀z∈O,∀ i,Y z i=X z i+((axisRead 1 z*κ:ℝ):ℂ)*J z i+L z i)
    (x:SpaceTimeModel) (xO:∀t:ℝ,x+t • eAxis 0∈O) (xR:∀t:ℝ,axisRead 1 (x+t • eAxis 0)=0) :
    gncActualComplexDotJet n J x=0 ∧ gncActualComplexDotJet (n+1) Y x=0 := by
  let z:=fun t:ℝ=>x+t • eAxis 0
  let U:=fun t=>gncActualComplexRadialWord n J (z t)
  let j:=fun t=>gncActualComplexDotJet n J (z t)
  let dj:=fun t i=>(⟨gncActualTimePartial (gncActualDotJet n (fun w=>(J w i).re)) (z t),
    gncActualTimePartial (gncActualDotJet n (fun w=>(J w i).im)) (z t)⟩:ℂ)
  let y:=fun t=>gncActualComplexDotJet (n+1) Y (z t)
  have B (W:SpaceTimeModel→Fin 2→ℂ) (BQ:∀z∈O,axisRead 1 z=0→∀ i,W z i=0) (i:Fin 2) :
      gncRealSheetVanishBelow O (fun z=>(W z i).re) 1 ∧
      gncRealSheetVanishBelow O (fun z=>(W z i).im) 1 := by
    constructor
    · intro w h r k K
      have K0:k=0:=by omega
      subst k
      change (W w i).re=0
      rw [BQ w h r i,Complex.zero_re]
    · intro w h r k K
      have K0:k=0:=by omega
      subst k
      change (W w i).im=0
      rw [BQ w h r i,Complex.zero_im]
  have SR (w:SpaceTimeModel) (h:w∈O) (i:Fin 2) :
      (Y w i).re=(X w i).re+(axisRead 1 w*(κ*(J w i).re)+(L w i).re) := by
    rw [same w h i]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have SI (w:SpaceTimeModel) (h:w∈O) (i:Fin 2) :
      (Y w i).im=(X w i).im+(axisRead 1 w*(κ*(J w i).im)+(L w i).im) := by
    rw [same w h i]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
  have YT (i:Fin 2) :
      (gncActualTimeFlatOrder O (n+1) (fun w=>(Y w i).re) ∧ gncRealSheetVanishBelow O (fun w=>(Y w i).re) 1) ∧
      (gncActualTimeFlatOrder O (n+1) (fun w=>(Y w i).im) ∧ gncRealSheetVanishBelow O (fun w=>(Y w i).im) 1) :=
    ⟨gnc_actual_Y_transport_time_order_and_first_word _ _ _ _ O o n κ
        (XT i).1 (JT i).1 (LT i).1 (B X X0 i).1 (B L L0 i).1 (fun w h=>SR w h i),
     gnc_actual_Y_transport_time_order_and_first_word _ _ _ _ O o n κ
        (XT i).2 (JT i).2 (LT i).2 (B X X0 i).2 (B L L0 i).2 (fun w h=>SI w h i)⟩
  have S (i:Fin 2) : ContDiffOn ℝ ∞ (fun w=>(J w i).re) O ∧
      ContDiffOn ℝ ∞ (fun w=>(J w i).im) O := ⟨(JT i).1.1,(JT i).2.1⟩
  have Pp := gnc_actual_zero_screen_time_derivative_makes_fixed_axis_metric O o p n pT x xO xR
  have Pq := gnc_actual_zero_screen_time_derivative_makes_fixed_axis_metric O o q n qT x xO xR
  have Ps := gnc_actual_zero_screen_time_derivative_makes_fixed_axis_metric O o s n sT x xO xR
  have PP : U 0=U P := by
    funext i
    apply Complex.ext
    · have D := gnc_actual_periodic_physical_radial_word (fun w=>(J w i).re) O o (S i).1 P
        x (by simpa only [zero_smul,add_zero] using xO 0) (xO P)
        (fun w h=>congrArg (fun v:Fin 2→ℂ=>(v i).re) (period w h)) n
      simpa only [U,z,zero_smul,add_zero,gncActualComplexRadialWord] using D
    · have D := gnc_actual_periodic_physical_radial_word (fun w=>(J w i).im) O o (S i).2 P
        x (by simpa only [zero_smul,add_zero] using xO 0) (xO P)
        (fun w h=>congrArg (fun v:Fin 2→ℂ=>(v i).im) (period w h)) n
      simpa only [U,z,zero_smul,add_zero,gncActualComplexRadialWord] using D
  have A (t:ℝ) : gncNullCutComplexStar (p x) (q x) (s x) (j t)=Complex.I • j t := by
    have W := gnc_actual_cut_star_dot_retains_same_helicity O o n (n+1) 0 (by omega)
      p q s pT qT sT det0 J 1 JT (fun i=>⟨fun _ _ _ k h=>(Nat.not_lt_zero k h).elim,
        fun _ _ _ k h=>(Nat.not_lt_zero k h).elim⟩) (by simpa using ji) (z t) (xO t) (xR t)
    rw [Pp t,Pq t,Ps t] at W
    simpa only [j,Complex.ofReal_one,one_mul] using W
  have C (t:ℝ) : gncNullCutComplexStar (p x) (q x) (s x) (y t)=(-Complex.I) • y t := by
    have W := gnc_actual_cut_star_dot_retains_same_helicity O o (n+1) (n+1) 1 (by omega)
      p q s pT qT sT det0 Y (-1) (fun i=>⟨(YT i).1.1,(YT i).2.1⟩)
      (fun i=>⟨(YT i).1.2,(YT i).2.2⟩) (by simpa using yi) (z t) (xO t) (xR t)
    rw [Pp t,Pq t,Ps t] at W
    simpa only [y,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using W
  have R (t:ℝ) : dj t+((((n+1:ℕ):ℝ)*κ:ℝ):ℂ) • j t=y t := by
    funext i
    have Rr := gnc_actual_Maxwell_raw_Y_transport _ _ _ _ _ O o n κ (a i) (ar i)
      (z t) (xO t) (xR t) (XT i).1.1 (JT i).1 (ET i).1 (LT i).1
      (fun w h=>closedR w h i) (fun w h=>SR w h i)
    have Ri := gnc_actual_Maxwell_raw_Y_transport _ _ _ _ _ O o n κ (a i) (ar i)
      (z t) (xO t) (xR t) (XT i).2.1 (JT i).2 (ET i).2 (LT i).2
      (fun w h=>closedI w h i) (fun w h=>SI w h i)
    apply Complex.ext
    · simpa only [dj,j,y,gncActualComplexDotJet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        gncActualTimePartial] using Rr.symm
    · simpa only [dj,j,y,gncActualComplexDotJet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
        gncActualTimePartial] using Ri.symm
  have Z := gnc_actual_periodic_raw_Y_and_J_dot_zero P κ (p x) (q x) (s x) P0 n U j dj y PP
    (fun t i=>gnc_actual_complex_radial_word_has_periodic_time_axis_derivative O o J S n x t (xO t) i)
    (fun t i=>gnc_actual_complex_dot_jet_has_time_axis_derivative O o J S n x t (xO t) i) A C R
  exact ⟨by simpa only [j,z,zero_smul,add_zero] using Z.1 0,
    by simpa only [y,z,zero_smul,add_zero] using Z.2 0⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_zero_screen_time_derivative_makes_fixed_axis_metric
#print axioms EMClassification.WedgeEdge.gnc_actual_Y_transport_time_order_and_first_word
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_physical_Maxwell_first_unknown_zero
