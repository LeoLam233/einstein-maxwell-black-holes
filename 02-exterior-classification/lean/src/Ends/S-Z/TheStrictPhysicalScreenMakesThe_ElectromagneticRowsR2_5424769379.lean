import C30RSeatEndsTheTrueEinsteinAndMaxwellCurrentsOnOneOriginalAngularScreenPayOneSmoothExactDivergenceOfTheShearAndFieldSquaresWithNoResidualWork
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge Tod3.ChartCovariance Tod3.StationaryPrimitive
noncomputable section

private theorem strictSquare(u v w:ℝ)(P:Fin 2→Fin 2→ℝ)(B:Fin 2→ℝ)
 (hp:0<u)(dp:0<u*w-v^2)(sym:P 1 0=P 0 1):
 let h:Matrix (Fin 2) (Fin 2) ℝ:=!![u,v;v,w]
 let s:=∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j*P j k*h k l*P i l
 let q:=∑i:Fin 2,∑k:Fin 2,h i k*B i*B k
 0≤s+2*q ∧ (s+2*q=0 ↔ (∀i j,P i j=0) ∧ ∀i,B i=0):=by
 intro h s q
 let d:=u*w-v^2
 let p:=u^2*P 0 0+2*u*v*P 0 1+v^2*P 1 1
 let y:=u*P 0 1+v*P 1 1
 let z:=P 1 1
 let t:=u*B 0+v*B 1
 have D:0<d:=dp
 have sqS:u^2*s=p^2+(2*d)*y^2+d^2*z^2:=by
   dsimp only [s,p,y,z,d]
   simp only [Fin.sum_univ_two,show h 0 0=u from rfl,show h 0 1=v from rfl,show h 1 0=v from rfl,show h 1 1=w from rfl,sym]
   ring
 have sqQ:u*q=t^2+d*(B 1)^2:=by
   dsimp only [q,t,d]
   simp only [Fin.sum_univ_two,show h 0 0=u from rfl,show h 0 1=v from rfl,show h 1 0=v from rfl,show h 1 1=w from rfl]
   ring
 have componentS:0≤(2*d)*y^2:=mul_nonneg (by positivity) (sq_nonneg _)
 have componentZ:0≤d^2*z^2:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
 have componentB:0≤d*(B 1)^2:=mul_nonneg D.le (sq_nonneg _)
 have sn:0≤s:=by
   by_contra! neg
   linarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos hp) neg,sqS,sq_nonneg p,componentS,componentZ]
 have qn:0≤q:=by
   by_contra! neg
   linarith only [mul_neg_of_pos_of_neg hp neg,sq_nonneg t,componentB,sqQ]
 refine ⟨by linarith,?_⟩
 constructor
 · intro zero
   have s0:s=0:=by linarith
   have q0:q=0:=by linarith
   rw [s0,mul_zero] at sqS
   rw [q0,mul_zero] at sqQ
   have kill(a:ℝ)(h:a^2=0):a=0:=by nlinarith
   have kZ:d^2*z^2=0:=by linarith only [sqS,componentZ,componentS,sq_nonneg p]
   have kY:(2*d)*y^2=0:=by linarith only [sqS,componentZ,componentS,sq_nonneg p]
   have kB:d*(B 1)^2=0:=by linarith only [sqQ,componentB,sq_nonneg t]
   have kP:p=0:=kill p (by linarith only [sqS,componentZ,componentS,sq_nonneg p])
   have kT:t=0:=kill t (by linarith only [sqQ,componentB,sq_nonneg t])
   have zz:P 1 1=0:=kill z ((mul_eq_zero.mp kZ).resolve_left (sq_pos_of_pos D).ne')
   have yy:y=0:=kill y ((mul_eq_zero.mp kY).resolve_left (mul_pos (by norm_num) D).ne')
   have bb:B 1=0:=kill _ ((mul_eq_zero.mp kB).resolve_left D.ne')
   have Y:P 0 1=0:=by
     dsimp only [y] at yy;rw [zz,mul_zero,add_zero] at yy
     exact (mul_eq_zero.mp yy).resolve_left hp.ne'
   have P0:P 0 0=0:=by
     dsimp only [p] at kP;simp only [Y,zz,mul_zero,add_zero] at kP
     exact (mul_eq_zero.mp kP).resolve_left (sq_pos_of_pos hp).ne'
   have B0:B 0=0:=by
     dsimp only [t] at kT;rw [bb,mul_zero,add_zero] at kT
     exact (mul_eq_zero.mp kT).resolve_left hp.ne'
   exact ⟨fun i j=>by fin_cases i <;> fin_cases j <;> first | exact P0 | exact Y | exact sym.trans Y | exact zz,
          fun i=>by fin_cases i <;> first | exact B0 | exact bb⟩
 · rintro ⟨P0,B0⟩
   simp only [s,q,P0,B0,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

/-- At an original physical angular screen, the inverse in the actual
Gaussian Einstein--Maxwell divergence is the inverse of *this* positive
Gram.  Vanishing is equivalent to vanishing of every true tensor row,
regardless of the written coordinates. -/
theorem the_true_positive_angular_screen_turns_its_original_charged_divergence_energy_into_a_strict_sum_of_squares_for_the_same_shear_and_material_Maxwell_defect
 {U:Set SpaceTimeModel}(A:ActualSmoothNHWrittenData U)(x:SpaceTimeModel)(hx:x∈U)
 (positive:0<A.a x)(S:Fin 2→Fin 2→ℝ)(B:Fin 2→ℝ)(sym:S 1 0=S 0 1):
 let h:=actualNHScreenInverse A.a A.b A.c x
 let V:=(∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,h i j*S j k*h k l*S i l)+2*(∑i:Fin 2,∑k:Fin 2,h i k*B i*B k)
 0≤V ∧ (V=0 ↔ (∀i j,S i j=0) ∧ ∀i,B i=0):=by
 let d:=gncScreenDet (A.a x) (A.b x) (A.c x)
 have det:0<d:=A.positive x hx
 have formula:d=A.a x*A.c x-(A.b x)^2:=by unfold d gncScreenDet;ring
 have prod:0<A.a x*A.c x:=by linarith [sq_nonneg (A.b x)]
 have cp:0<A.c x:=pos_of_mul_pos_right prod positive.le
 have inv:A.c x/d*(A.a x/d)-(-A.b x/d)^2=1/d:=by
   field_simp [det.ne'];rw [formula];ring
 apply strictSquare (A.c x/d) (-A.b x/d) (A.a x/d) S B (div_pos cp det) _ sym
 rw [inv];exact one_div_pos.mpr det

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_positive_angular_screen_turns_its_original_charged_divergence_energy_into_a_strict_sum_of_squares_for_the_same_shear_and_material_Maxwell_defect
