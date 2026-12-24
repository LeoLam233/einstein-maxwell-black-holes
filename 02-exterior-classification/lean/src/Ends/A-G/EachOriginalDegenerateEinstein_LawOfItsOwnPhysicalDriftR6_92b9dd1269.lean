import C30RSeatEndsTheThreeRealKillingRowsOfAnActualDegenerateAngularRoomGiveTheWholeFrechetMetricTransportIdentityOnAllItsOriginalTangentColumnsR2
import C30RSeatEndsTheActualVanishingChargedHorizonShearPaysTheOrdinaryKillingRowsOfItsOwnRaisedDriftAndCovariantScreenMetricInTheirGenuineCoordinateDirections
import C30RSeatEndsTheTrueMaterialDriftOfAZeroGravityEinsteinMaxwellHorizonActuallyFixesItsOwnSolenoidalDensityEverywhereIncludingInVacuumR2
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

private theorem scalarCoefficientOfFixedVector {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (x:V):ContDiff ℝ ∞ (fun z:ℝ=>z • x):=contDiff_smul_const x

private theorem the_same_raised_angle_vector {U:Set E}(A:ActualSmoothNHWrittenData U)(B:Set Y)(bo:IsOpen B)(g:Y→ℝ)(gs:ContDiffOn ℝ ∞ g B):
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 let Γ:=g ∘ P
 let p:=fun i=>D i Γ
 let w:=fun i (z:E)=>p i z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 ∀y∈B,chargedNativePhysicalDriftVector A g y=(originalNHNativeRaised A w 0 (L y),originalNHNativeRaised A w 1 (L y)):=by
 intro L P Γ p w y hy
 let b:=trueChargedAngularBasis
 have xy:P (L y)=y:=by ext <;> simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have basis(i:Fin 2):P (eAxis (actualNHScreenIx i))=b i:=by
   fin_cases i <;> ext <;> simp [P,b,trueChargedAngularBasis,actualNHScreenIx,chargedGaussianAngleProjection,axisRead,eAxis]
 have d(i:Fin 2):p i (L y)=fderiv ℝ g y (b i):=by
   have dg:DifferentiableAt ℝ g (P (L y)):=by rw [xy];exact (gs.contDiffAt (bo.mem_nhds hy)).differentiableAt (by simp)
   change fderiv ℝ (g ∘ P) (L y) (eAxis (actualNHScreenIx i))=_
   rw [(dg.hasFDerivAt.comp (L y) P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,xy,basis]
 let η:=chargedNativePhysicalDriftOneForm A g y
 have row(i:Fin 2):η (b i)=w i (L y):=by
   change fderiv ℝ g y (b i)+g y*chargedPhysicalDrift A (L y) (b i)=p i (L y)+g (P (L y))*actualNHScreenOneForm A.h₁ A.h₂ i (L y)
   rw [d,xy];fin_cases i <;> simp [b,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,actualNHScreenOneForm]
 exact (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y η w row).1

/-- The true field equations and compact balance deliver the ordinary
Killing identity in genuine angular coordinates for the precise metric
and velocity that enter the normalized four-dimensional model. -/
theorem each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (i:C)(y:Y)(hy:y∈Metric.ball (chartAt Y i i) (A i).d):
 let Cg:=A i;let g:=Γ ∘ (chartAt Y i).symm;let V:=chargedNativePhysicalDriftVector Cg.A g
 let G:=originalChargedAngularGram Cg.A ∘ chargedGaussianAngleInjection
 ContDiffAt ℝ ∞ G y ∧ ContDiffAt ℝ ∞ V y ∧ ∀u v:Y,
 fderiv ℝ G y (V y) u v+G y (fderiv ℝ V y u) v+G y u (fderiv ℝ V y v)=0:=by
 intro R g V G
 let L:=chargedGaussianAngleInjection;let P:=chargedGaussianAngleProjection
 let e:=trueChargedAngularBasis;let p:=nativeOriginalMaterialCoordinate
 let B:=Metric.ball (chartAt Y i i) R.d
 let O:=originalChargedGaussianWrittenRoom R.δ R.O
 let z:=L y
 have op:IsOpen O:=(isOpen_Ioo.prod (isOpen_univ.prod R.op)).preimage actualSingleNullCollarRead.continuous
 have pt(t:Y)(ht:t∈B):L t∈O:=by
   have coord:actualSingleNullCollarRead (L t)=(0,0,t):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   change actualSingleNullCollarRead _∈Ioo (-R.δ) R.δ×ˢ((univ:Set ℝ)×ˢR.O)
   rw [coord];have h:=R.positive.1.trans_le R.width
   exact ⟨⟨neg_lt_zero.mpr h,h⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall ht)⟩
 have hz:z∈O:=pt y hy
 have reg:ContDiffOn ℝ ∞ g B:=by
   intro t ht
   have tar:t∈(chartAt Y i).target:=R.sub (R.ball (Metric.ball_subset_closedBall ht))
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((chartAt Y i).open_target.mem_nhds tar)))).contDiffWithinAt
 have gy:=reg.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
 have vsm:ContDiffAt ℝ ∞ V y:=(the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell R g y gy hy).2.1
 have coeff(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O):ContDiffAt ℝ ∞ (f ∘ L) y:=(fs.contDiffAt (op.mem_nhds hz)).comp y L.contDiff.contDiffAt
 let a:=ContinuousLinearMap.fst ℝ ℝ ℝ;let b:=ContinuousLinearMap.snd ℝ ℝ ℝ
 have form:G=(fun t:Y=>R.A.a (L t) • a.smulRight a + R.A.b (L t) • a.smulRight b + R.A.b (L t) • b.smulRight a + R.A.c (L t) • b.smulRight b):=by
   funext t;apply ContinuousLinearMap.ext;intro u;apply ContinuousLinearMap.ext;intro v
   change u.1*(R.A.a (L t)*v.1+R.A.b (L t)*v.2)+u.2*(R.A.b (L t)*v.1+R.A.c (L t)*v.2)=
     R.A.a (L t)*(u.1*v.1)+R.A.b (L t)*(u.1*v.2)+R.A.b (L t)*(u.2*v.1)+R.A.c (L t)*(u.2*v.2)
   ring
 have term(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f O)(B:Y→L[ℝ]Y→L[ℝ]ℝ):ContDiffAt ℝ ∞ (fun t:Y=>f (L t) • B) y:=by
   have kw:ContDiff ℝ ∞ (fun z:ℝ=>z • B):=scalarCoefficientOfFixedVector B
   exact kw.contDiffAt.comp y (coeff f fs)
 have gsm:ContDiffAt ℝ ∞ G y:=by
   rw [form]
   exact (((term _ R.A.aC (a.smulRight a)).add (term _ R.A.bC (a.smulRight b))).add (term _ R.A.bC (b.smulRight a))).add (term _ R.A.cC (b.smulRight b))
 refine ⟨gsm,vsm,?_⟩
 apply the_native_frechet_metric_transport_of_the_same_actual_material_field_is_zero_on_all_angular_columns_from_its_original_coordinate_Killing_rows G V y (gsm.differentiableAt (by simp)) (vsm.differentiableAt (by simp))
 let f:=g ∘ P; let w:=fun k (x:E)=>D k f x+f x*actualNHScreenOneForm R.A.h₁ R.A.h₂ k x
 let vr:=originalNHNativeRaised R.A w
 let gr:=fun k l (x:E)=>actualNHScreenCov R.A.a R.A.b R.A.c x k l
 have regf:ContDiffAt ℝ ∞ f z:=by
   have yy:P z=y:=by ext <;> simp [P,z,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
   have h:ContDiffAt ℝ ∞ g (P z):=yy.symm ▸ gy
   exact h.comp z P.contDiff.contDiffAt
 have wreg(k:Fin 2):DifferentiableAt ℝ (w k) z:=by
   have d:ContDiffAt ℝ ∞ (D k f) z:=(regf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   exact (d.add (regf.mul ((R.A.screen_h_smooth k).contDiffAt (op.mem_nhds hz)))).differentiableAt (by simp)
 have zero:=one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room A owns Γ gs gp pde
 have law:=the_vanishing_shear_on_the_original_charged_horizon_makes_its_own_native_velocity_satisfy_every_covariant_metric_Killing_row R.A op z hz w wreg ((zero i y hy).1)
 have Gread(k l:Fin 2)(t:Y):G t (e k) (e l)=gr k l (L t):=by
   change originalChargedAngularGram R.A (L t) (e k) (e l)=_
   rw [originalChargedAngularGram_apply];fin_cases k <;> fin_cases l <;> simp [gr,e,trueChargedAngularBasis,chargedTrueScreenG,actualNHScreenCov]
 have Vread(k:Fin 2)(t:Y)(ht:t∈B):p k (V t)=vr k (L t):=by
   have eq:V t=(vr 0 (L t),vr 1 (L t)):=the_same_raised_angle_vector R.A B Metric.isOpen_ball g reg t ht
   fin_cases k <;> rw [eq] <;> rfl
 have Rg(k a b:Fin 2):fderiv ℝ (fun t=>G t (e a) (e b)) y (e k)=D k (gr a b) z:=by
   rw [show (fun t=>G t (e a) (e b))=gr a b ∘ L from funext (Gread a b)]
   exact the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative _ y (((R.A.screen_entries_smooth a b).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)) k
 have Rv(a k:Fin 2):fderiv ℝ (p k ∘ V) y (e a)=D a (vr k) z:=by
   have eq:(p k ∘ V)=ᶠ[𝓝 y](vr k ∘ L):=by filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht;exact Vread k t ht
   have diff:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux R.A op z hz w wreg).1 k
   rw [eq.fderiv_eq]
   exact the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative _ y diff a
 intro a b
 change (∑k:Fin 2,p k (V y)*fderiv ℝ (fun t=>G t (e a) (e b)) y (e k))+
   (∑k:Fin 2,G y (e k) (e b)*fderiv ℝ (p k ∘ V) y (e a))+(∑k:Fin 2,G y (e a) (e k)*fderiv ℝ (p k ∘ V) y (e b))=0
 simp only [Rg,Rv]
 simp only [fun k=>Vread k y hy,Gread]
 exact law a b
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift
