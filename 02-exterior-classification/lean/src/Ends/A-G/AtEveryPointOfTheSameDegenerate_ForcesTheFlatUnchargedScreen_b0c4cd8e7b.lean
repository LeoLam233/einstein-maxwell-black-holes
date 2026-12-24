import C30RSeatEndsTheNativeChargedHorizonHamiltonianMinusItsOwnWeightedChargeOverThePositiveDensityIsExactlyTheOriginalGaussianLapseCoefficientAndHasZeroAngularDerivativeR3
open Set Function Filter Matrix
open scoped Manifold Topology BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
local notation "E" => SpaceTimeModel
local notation "D" => originalNHNativeAngularDerivative

private theorem posNorm {U:Set E}(A:ActualSmoothNHWrittenData U)(x:E)(hx:x∈U)(hpos:0<A.a x)(w:Fin 2→E→ℝ):
 let n:=originalNHNativeNormSquare A w x
 0≤n ∧ (n=0→∀i,w i x=0):=by
 intro n
 let a:=A.a x;let b:=A.b x;let c:=A.c x;let s:=w 0 x;let t:=w 1 x
 let det:=a*c-b^2
 have hdet:0<det:=A.positive x hx
 have id:a*det*n=(a*t-b*s)^2+det*s^2:=by
   dsimp only [n,originalNHNativeNormSquare]
   simp only [Fin.sum_univ_two,actualNHScreenInverse]
   change a*det*((c/det*s*s+(-b/det)*s*t)+((-b/det)*t*s+a/det*t*t))=(a*t-b*s)^2+det*s^2
   field_simp [hdet.ne'];dsimp only [det];ring
 have hk:=mul_pos hpos hdet
 constructor
 · by_contra! hh
   have bad:=mul_neg_of_pos_of_neg hk hh
   linarith only [bad,id,sq_nonneg (a*t-b*s),mul_nonneg hdet.le (sq_nonneg s)]
 · intro hz
   rw [hz,mul_zero] at id
   have h₀:s=0:=by
     by_contra ns
     linarith only [id,sq_nonneg (a*t-b*s),mul_pos hdet (sq_pos_of_ne_zero ns)]
   rw [h₀] at id
   simp only [mul_zero,sub_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at id
   have h₁:t=0:=(mul_eq_zero.mp (show a*t=0 by nlinarith only [id])).resolve_left hpos.ne'
   intro k;fin_cases k
   · exact h₀
   · exact h₁

/-- If the balance were nonnegative, the actual Hamiltonian would make the
Laplacian nonnegative everywhere.  At a harmonic critical point equality
forces the original electromagnetic field, drift, and curvature to vanish. -/
theorem the_true_Gaussian_balance_gives_a_positive_Laplacian_source_and_its_exact_unpaid_flat_exception_at_each_original_angular_point
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(z:E)(hz:z∈U)(ax:axisRead 1 z=0)
 (ha:0<A.a z)(em:EinsteinMaxwellAt A.metric A.field z)(g:E→ℝ)(gs:ContDiffOn ℝ ∞ g U)(gp:0<g z):
 let p:=fun i=>D i g
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let w:=fun i (x:E)=>p i x+g x*n i x
 let v:=originalNHNativeRaised A w
 let h:=fun i j=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A w
 let E₂:=originalNHNativeCovectorDerivative A p
 let Δ:=∑i:Fin 2,∑j:Fin 2,h i j*E₂ i j z
 let a:=originalNHNativeNormSquare A w z
 let P:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ z
 let Z:=g z*A.ellV z-a/g z
 (∑i:Fin 2,∑j:Fin 2,h i j*S i j z)=0→(∑i:Fin 2,v i z*p i z)=0→0≤Z→
 0≤Δ ∧ (Δ=0→Z=0 ∧ a=0 ∧ P=0 ∧
    ((∀i,p i z=0)→(∀i,n i z=0) ∧ ∀i j,actualNHNativeScreenRicci A.a A.b A.c z i j=0)):=by
 intro p n w v h S E₂ Δ a P Z tr wg balance
 let b:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ z
 have J:(g z*A.ψ z)^2+(g z*b)^2=(g z)^2*P:=by dsimp only [P,actualNHScreenElectromagneticPotential,b];ring
 have posP:0≤P:=add_nonneg (sq_nonneg _) (sq_nonneg _)
 have norm:=posNorm A z hz ha w
 have read:=the_original_gaussian_coefficient_times_its_density_minus_the_native_drift_norm_over_that_density_is_the_material_Hamiltonian_minus_the_same_weighted_charge_over_the_same_density A op z hz ax em g gs gp tr wg
 change Z=(Δ-a/g z)/2-((g z*A.ψ z)^2+(g z*b)^2)/g z at read
 rw [J] at read
 have val:Δ=2*Z+a/g z+2*g z*P:=by field_simp [gp.ne'] at read ⊢;linear_combination -read
 have v₁:=div_nonneg norm.1 gp.le
 have v₂:=mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) gp.le) posP
 refine ⟨by linarith only [val,balance,v₁,v₂],?_⟩
 intro zero
 have z0:Z=0:=by linarith only [val,zero,balance,v₁,v₂]
 have z1:a/g z=0:=by linarith only [val,zero,balance,v₁,v₂]
 have an:a=0:=(div_eq_zero_iff.mp z1).resolve_right gp.ne'
 have pz:P=0:=by
   have t:2*g z*P=0:=by linarith only [val,zero,z0,z1]
   exact (mul_eq_zero.mp t).resolve_left (mul_ne_zero (by norm_num) gp.ne')
 refine ⟨z0,an,pz,?_⟩
 intro dp
 have wn:=norm.2 an
 have nn(i:Fin 2):n i z=0:=by
   have q:=wn i;change p i z+g z*n i z=0 at q;rw [dp,zero_add] at q;exact (mul_eq_zero.mp q).resolve_left gp.ne'
 have pn:originalNHNativeNormSquare A p z=0:=by simp [originalNHNativeNormSquare,dp]
 obtain ⟨K,ric,kval,_⟩:=the_actual_sourcefree_charged_screen_and_solenoidal_density_give_the_same_gauss_curvature_and_the_whole_trace_free_material_shear_without_differentiating_a_chosen_curvature A op z hz ax em.1 em.2.2 g gs gp tr
 change K=Δ/(2*g z)+(a-originalNHNativeNormSquare A p z)/(4*g z^2)+P at kval
 rw [zero,an,pn,pz] at kval
 have k0:K=0:=by simpa using kval
 exact ⟨nn,fun i j=>(ric i j).trans (by rw [k0,zero_mul])⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_Gaussian_balance_gives_a_positive_Laplacian_source_and_its_exact_unpaid_flat_exception_at_each_original_angular_point
