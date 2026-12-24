import C30RSeatEndsTheActualCountedDegenerateHorizonDeterminesASingleRaisedPhysicalEinsteinMaxwellFluxInAllNativeAngularRoomsFromItsOneWeightedDensityR2
import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3
open Set Function Filter Matrix
open scoped Topology ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ

theorem the_density_times_the_actual_covariant_angular_flux_in_the_physical_atlas_has_precisely_the_two_written_components_of_the_original_positive_divergence
 {O:Set E}(A:ActualSmoothNHWrittenData O)(op:IsOpen O)(y:Y)(hx:chargedGaussianAngleInjection y∈O)
 (einstein:∀i j,ricci A.metric (chargedGaussianAngleInjection y) i j=2*emStress A.metric A.field (chargedGaussianAngleInjection y) i j)
 (maxwell:∀i j k,exteriorDerivative (hodgeTwo A.metric A.field) (chargedGaussianAngleInjection y) i j k=0)
 (Γ:E→ℝ)(gs:ContDiffOn ℝ ∞ Γ O):
 let D:=originalNHNativeAngularDerivative
 let p:=fun i=>D i Γ
 let n:=actualNHScreenOneForm A.h₁ A.h₂
 let W:=fun i z=>p i z+Γ z*n i z
 let h:=fun i j z=>actualNHScreenInverse A.a A.b A.c z i j
 let S:=originalNHNativeSymmetricDerivative A W
 let E₂:=originalNHNativeCovectorDerivative A p
 let Δ:=fun z=>∑i:Fin 2,∑j:Fin 2,h i j z*E₂ i j z
 let v:=originalNHNativeRaised A W
 let source:=actualNHScreenElectromagneticPotential A.ψ A.a A.b A.c A.ζ
 let ρ:=actualNHScreenDensity A.a A.b A.c
 let Q:=fun j (z:SpaceTimeModel)=>∑k:Fin 2,S j k z*v k z
 let Z:=fun i (z:SpaceTimeModel)=>ρ z*originalNHNativeRaised A Q i z-Δ z*(ρ z*v i z)/2
 let β:=actualNHScreenPhysicalMagnetism A.a A.b A.c A.ζ
 let u:=fun z=>Γ z*A.ψ z;let w:=fun z=>Γ z*β z
 let f:=fun z=>Γ z*source z
 let m₁:=fun z=>(2:ℝ)*u z*D 1 w z-f z*(ρ z*v 0 z)
 let m₀:=fun z=>(2:ℝ)*u z*D 0 w z+f z*(ρ z*v 1 z)
 let C₀:=fun z=>Z 0 z-m₁ z;let C₁:=fun z=>Z 1 z+m₀ z
 let x:=chargedGaussianAngleInjection y
 (∑i:Fin 2,∑j:Fin 2,h i j x*S i j x)=0 →
 ρ x • chargedNativeActualFluxVector A (Γ ∘ chargedGaussianAngleInjection) y=(2*C₀ x,2*C₁ x):=by
 intro D p n W h S E₂ Δ v source ρ Q Z β u w f m₁ m₀ C₀ C₁ x trace
 let L:=chargedGaussianAngleInjection
 let g:=Γ ∘ L
 let form:=chargedNativePhysicalDriftOneForm A g
 let V:=chargedNativePhysicalDriftVector A g
 let N:=chargedNativePhysicalDriftNorm A g
 let norm:=originalNHNativeNormSquare A W
 let U:=trueChargedAngularBasis
 let jF:=chargedNativeActualFluxCovector A g y
 have ax:axisRead 1 x=0:=by simp [x,chargedGaussianAngleInjection,axisRead,eAxis]
 have pos:0<ρ x:=Real.sqrt_pos.mpr (A.positive x hx)
 have sd(t:E→ℝ)(c:ContDiffOn ℝ ∞ t O):DifferentiableAt ℝ t x:=(c.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have hs(i j:Fin 2):ContDiffOn ℝ ∞ (h i j) O:=A.screen_inverse_entries_smooth i j
 have ws(i:Fin 2):ContDiffOn ℝ ∞ (W i) O:=(actual_chartPartial_smoothCoefficients Γ O op gs (actualNHScreenIx i)).add (gs.mul (A.screen_h_smooth i))
 have ns:ContDiffOn ℝ ∞ norm O:=by
   let row:=fun i j (z:E)=>h i j z*W i z*W j z
   have rs(i j:Fin 2):ContDiffOn ℝ ∞ (row i j) O:=((hs i j).mul (ws i)).mul (ws j)
   change ContDiffOn ℝ ∞ (fun z=>∑i:Fin 2,∑j:Fin 2,row i j z) O
   simp only [Fin.sum_univ_two];exact ((rs 0 0).add (rs 0 1)).add ((rs 1 0).add (rs 1 1))
 have space:∀ᶠz in 𝓝 y,L z∈O:=L.continuous.continuousAt (op.mem_nhds hx)
 have hvec(z:Y)(i:Fin 2):chargedPhysicalDrift A (L z) (U i)=n i (L z):=by
   fin_cases i <;> simp [U,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,n,actualNHScreenOneForm]
 have cmp(z:Y)(hz:L z∈O)(i:Fin 2):form z (U i)=W i (L z):=by
   change fderiv ℝ (Γ ∘ L) z (U i)+Γ (L z)*chargedPhysicalDrift A (L z) (U i)=_
   rw [the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative Γ z ((gs.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)),hvec]
 have read(z:Y)(hz:L z∈O):V z=(v 0 (L z),v 1 (L z)) ∧ N z=norm (L z):=
   the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A z (form z) W (cmp z hz)
 have vg:= (read y hx).1
 have vcol:(![(V y).1,(V y).2]:Fin 2→ℝ)=(fun i=>v i x):=by rw [vg];funext i;fin_cases i <;> rfl
 have dn(j:Fin 2):fderiv ℝ N y (U j)=D j norm x:=by
   have germ:N=ᶠ[𝓝 y](norm ∘ L):=space.mono (fun z h=>(read z h).2)
   rw [germ.fderiv_eq]
   exact the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative norm y (sd _ ns) j
 have dψ(j:Fin 2):fderiv ℝ (A.ψ ∘ L) y (U j)=D j A.ψ x:=the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative A.ψ y (sd _ A.ψC) j
 have ca(t:E→ℝ)(s:ContDiffOn ℝ ∞ t O):ContDiffAt ℝ ∞ (t ∘ L) y:=(s.contDiffAt (op.mem_nhds hx)).comp y L.contDiff.contDiffAt
 have gf:ContDiffAt ℝ ∞ g y:=ca _ gs
 have fs:ContDiffAt ℝ ∞ form y:=(gf.fderiv_right (m:=∞) (by simp)).add (gf.smul (((ca _ A.h₁C).smul contDiffAt_const).add ((ca _ A.h₂C).smul contDiffAt_const)))
 have vort(j:Fin 2):originalMaterialAngularVorticity form y (V y) (U j)=∑i:Fin 2,v i x*(D i (W j) x-D j (W i) x):=by
   have t:=contracting_the_true_exterior_derivative_on_the_actual_counted_zero_section_reads_the_antisymmetrized_four_dimensional_derivatives_on_both_original_angular_columns form W y (V y) (fs.differentiableAt (by simp)) (fun i=>sd _ (ws i)) (space.mono (fun z h=>cmp z h)) j
   rw [vcol] at t;exact t
 have area(j:Fin 2):((A.ζ x) • chargedNativeScreenTwoForm) (V y) (U j)=∑i:Fin 2,v i x*A.field x (actualNHScreenIx i) (actualNHScreenIx j):=by
   have t:=the_two_tangential_rows_of_the_genuine_Faraday_field_at_a_zero_gravity_horizon_are_its_true_magnetic_area_on_the_same_original_inputs A x (V y) j
   rw [vcol] at t
   exact t
 have hv:chargedPhysicalDrift A x (V y)=∑i:Fin 2,v i x*n i x:=by
   rw [vg,Fin.sum_univ_two]
   change A.h₁ x*v 0 x+A.h₂ x*v 1 x=v 0 x*A.h₁ x+v 1 x*A.h₂ x;ring
 let cov:=actualNHScreenCov A.a A.b A.c x
 have orig:=the_original_componentwise_physical_Einstein_and_Maxwell_angular_density_flux_has_exactly_the_Cartan_Faraday_covector_of_its_same_spacetime_screen A op x hx ax einstein maxwell Γ gs trace
 have eq(i:Fin 2):2*(cov.mulVec ![C₀ x,C₁ x]) i=ρ x*jF (U i):=by
   change _=ρ x*(fderiv ℝ N y (U i)+originalMaterialAngularVorticity form y (V y) (U i)+
     (chargedPhysicalDrift A x (V y)-2*Γ x*A.ellV x)*form y (U i)+
     4*Γ x*A.ψ x*(((A.ζ x) • chargedNativeScreenTwoForm) (V y) (U i)+Γ x*(fderiv ℝ (A.ψ ∘ L) y (U i)-A.ψ x*chargedPhysicalDrift A x (U i))))
   rw [dn,vort,hv,cmp y hx,area,dψ,hvec y]
   exact orig i
 let t:Y:=(2*C₀ x/ρ x,2*C₁ x/ρ x)
 have lower(z:Y):chargedTrueScreenG A x t z=jF z:=by
   have s:=eq 0;have q:=eq 1
   simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at s q
   change 2*(A.a x*C₀ x+A.b x*C₁ x)=ρ x*jF (1,0) at s
   change 2*(A.b x*C₀ x+A.c x*C₁ x)=ρ x*jF (0,1) at q
   have split:z=z.1 • ((1,0):Y)+z.2 • ((0,1):Y):=by ext <;> simp
   have jz:jF z=z.1*jF (1,0)+z.2*jF (0,1):=calc
    jF z=jF (z.1 • ((1,0):Y)+z.2 • ((0,1):Y)):=congrArg jF split
    _=_:=by simp only [map_add,map_smul,smul_eq_mul]
   rw [jz]
   change A.a x*(2*C₀ x/ρ x)*z.1+A.b x*((2*C₀ x/ρ x)*z.2+(2*C₁ x/ρ x)*z.1)+A.c x*(2*C₁ x/ρ x)*z.2=_
   field_simp [pos.ne'];linear_combination z.1*s+z.2*q
 have sharp:= (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen A x hx jF t).1 lower
 change ρ x • chargedPhysicalPlaneSharp A x jF=_
 rw [←sharp];ext <;> dsimp [t] <;> field_simp [pos.ne']
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_density_times_the_actual_covariant_angular_flux_in_the_physical_atlas_has_precisely_the_two_written_components_of_the_original_positive_divergence
