import C30RSeatEndsTheTrueMaterialDriftOfAZeroGravityEinsteinMaxwellHorizonActuallyFixesItsOwnSolenoidalDensityEverywhereIncludingInVacuumR2
import C30RSeatEndsTheNativeChargedHorizonHamiltonianMinusItsOwnWeightedChargeOverThePositiveDensityIsExactlyTheOriginalGaussianLapseCoefficientAndHasZeroAngularDerivativeR3
import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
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

private def trueHorizonDataRestrictedToItsInnerEquationRoom {U V:Set E}(A:ActualSmoothNHWrittenData U)(s:V⊆U):ActualSmoothNHWrittenData V:=
 ⟨A.ellV,A.h₁,A.h₂,A.a,A.b,A.c,A.ψ,A.ζ,A.ellC.mono s,A.h₁C.mono s,A.h₂C.mono s,A.aC.mono s,A.bC.mono s,A.cC.mono s,A.ψC.mono s,A.ζC.mono s,fun z hz=>A.positive z (s hz),fun z hz=>A.time z (s hz),fun z hz=>A.radial z (s hz)⟩

private theorem the_same_norm {U:Set E}(A:ActualSmoothNHWrittenData U)(B:Set Y)(bo:IsOpen B)(g:Y→ℝ)(gs:ContDiffOn ℝ ∞ g B):
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 let Γ:=g ∘ P
 let p:=fun i=>D i Γ
 let w:=fun i (z:E)=>p i z+Γ z*actualNHScreenOneForm A.h₁ A.h₂ i z
 ∀y∈B,chargedNativePhysicalDriftNorm A g y=originalNHNativeNormSquare A w (L y):=by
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
 exact (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction A y η w row).2

/-- On the original connected component there is only one value of the
quadratic lapse balance.  All fields and all radii refer to that same counted
reference; the prescribed datum is the solenoidal density, not its balance. -/
theorem the_same_actual_original_Einstein_Maxwell_end_has_a_single_angularly_constant_native_balance_read_from_its_own_quadratic_lapse_and_material_drift
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 let e:=fun i:C=>chartAt Y i
 let g:=fun i:C=>Γ ∘ (e i).symm
 ∃a₀:ℝ,∀i y,y∈Metric.ball (e i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (g i) y=a₀:=by
 classical
 intro e g
 obtain ⟨Z,zs,zread⟩:=the_original_quadratic_Gaussian_coefficient_and_the_norm_of_its_own_charged_material_drift_define_one_smooth_intrinsic_balance_scalar_on_the_entire_physical_angular_component A Γ gs gp
 let O:=fun i:C=>Metric.ball (e i i) (A i).d
 let L:=chargedGaussianAngleInjection
 let P:=chargedGaussianAngleProjection
 have tgt(i:C){y:Y}(hy:y∈O i):y∈(e i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C):ContDiffOn ℝ ∞ (g i) (O i):=by
   intro y hy
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((e i).open_target.mem_nhds (tgt i hy))))).contDiffWithinAt
 have vanish:=one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room A owns Γ gs gp pde
 have Wzero:=the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle A owns Γ gs gp pde
 have dz(i:C)(y:Y)(hy:y∈O i):fderiv ℝ (Z ∘ (e i).symm) y=0:=by
   let R:=A i
   let V:=originalChargedGaussianWrittenRoom R.w (O i)
   let U:=originalChargedGaussianWrittenRoom R.δ R.O
   have op:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
   have sub:V⊆U:=by intro z hz;exact ⟨⟨(neg_le_neg R.width).trans_lt hz.1.1,hz.1.2.trans_le R.width⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall hz.2.2)⟩
   let B:=trueHorizonDataRestrictedToItsInnerEquationRoom R.A sub
   have proj:MapsTo P V (O i):=fun z hz=>hz.2.2
   have axis:MapsTo L (O i) V:=by
     intro t ht
     have coord:actualSingleNullCollarRead (L t)=(0,0,t):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
     change actualSingleNullCollarRead (L t)∈Ioo (-R.w) R.w×ˢ((univ:Set ℝ)×ˢO i)
     rw [coord];exact ⟨⟨neg_lt_zero.mpr R.positive.1,R.positive.1⟩,mem_univ _,ht⟩
   let f:=g i ∘ P
   let p:=fun k=>D k f
   let w:=fun k (z:E)=>p k z+f z*actualNHScreenOneForm B.h₁ B.h₂ k z
   let v:=originalNHNativeRaised B w
   let h:=fun k l (z:E)=>actualNHScreenInverse B.a B.b B.c z k l
   have em(z:E)(hz:z∈V):EinsteinMaxwellAt B.metric B.field z:=(R.equation z hz).1
   obtain ⟨gr,trace⟩:=the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon B op Metric.isOpen_ball proj axis (owns i).2 (g i) (reg i) (pde i)
   have wz(t:Y)(ht:t∈O i):∀k l,originalNHNativeSymmetricDerivative B w k l (L t)=0:=(vanish i t ht).1
   have pw(k:Fin 2):ContDiffOn ℝ ∞ (p k) V:=actual_chartPartial_smoothCoefficients f V op gr (actualNHScreenIx k)
   have ws(k:Fin 2):ContDiffOn ℝ ∞ (w k) V:=(pw k).add (gr.mul (B.screen_h_smooth k))
   let n:=originalNHNativeNormSquare B w
   let zf:=fun z:E=>f z*B.ellV z-n z/f z
   have xy(t:Y):P (L t)=t:=by ext <;>simp [P,L,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have work(t:Y)(ht:t∈O i):(∑k:Fin 2,v k (L t)*p k (L t))=0:=by
     have wd:=differentiating_the_actual_angular_density_in_its_own_native_drift_is_the_literal_old_raised_covector_applied_to_that_same_density_on_the_zero_section B (O i) Metric.isOpen_ball (g i) (reg i) t ht
     rw [Fin.sum_univ_two];exact wd.symm.trans (Wzero i t ht)
   have law:=the_same_actual_gaussian_lapse_Hamiltonian_has_zero_angular_derivative_everywhere_on_the_original_axis_after_the_physical_Maxwell_and_shear_squares_and_material_density_derivative_vanish B op (O i) Metric.isOpen_ball axis f gr (fun z _ _=>gp _) (fun z hz _=>em z hz) (fun z hz _=>trace z hz) wz (fun t ht=>(vanish i t ht).2) work y hy
   have hess:ContDiffOn ℝ ∞ n V:=by
     change ContDiffOn ℝ ∞ (fun z=>∑k:Fin 2,∑l:Fin 2,h k l z*w k z*w l z) V
     have hh(k l:Fin 2):ContDiffOn ℝ ∞ (h k l) V:=B.screen_inverse_entries_smooth k l
     simp only [Fin.sum_univ_two];exact ((((hh 0 0).mul (ws 0)).mul (ws 0)).add (((hh 0 1).mul (ws 0)).mul (ws 1))).add ((((hh 1 0).mul (ws 1)).mul (ws 0)).add (((hh 1 1).mul (ws 1)).mul (ws 1)))
   have zreg:ContDiffOn ℝ ∞ zf V:=(gr.mul B.ellC).sub (hess.div gr (fun z _=>(gp _).ne'))
   have val(t:Y)(ht:t∈O i):Z ((e i).symm t)=zf (L t):=by
     rw [zread i t ht]
     change (g i t)*B.ellV (L t)-chargedNativePhysicalDriftNorm B (g i) t/(g i t)=g i (P (L t))*B.ellV (L t)-n (L t)/g i (P (L t))
     rw [xy,the_same_norm B (O i) Metric.isOpen_ball (g i) (reg i) t ht]
   have germ:(Z ∘ (e i).symm)=ᶠ[𝓝 y](zf ∘ L):=by filter_upwards [Metric.isOpen_ball.mem_nhds hy] with t ht using val t ht
   have zfd:DifferentiableAt ℝ zf (L y):=(zreg.contDiffAt (op.mem_nhds (axis hy))).differentiableAt (by simp)
   have basis(k:Fin 2):fderiv ℝ (Z ∘ (e i).symm) y (trueChargedAngularBasis k)=0:=(DFunLike.congr_fun (germ.fderiv_eq (𝕜:=ℝ)) _).trans ((the_derivative_of_the_actual_restricted_scalar_in_each_angular_basis_is_exactly_the_same_four_dimensional_gaussian_derivative zf y zfd k).trans (law.1 k))
   apply ContinuousLinearMap.ext;intro u
   have uv:u=u.1 • trueChargedAngularBasis 0+u.2 • trueChargedAngularBasis 1:=by ext <;> simp [trueChargedAngularBasis]
   calc fderiv ℝ (Z ∘ (e i).symm) y u= fderiv ℝ (Z ∘ (e i).symm) y (u.1 • trueChargedAngularBasis 0+u.2 • trueChargedAngularBasis 1):=congrArg _ uv
        _=0:=by simp only [map_add,map_smul,basis,smul_zero,add_zero]
 have constant:=an_actual_smooth_scalar_with_all_angular_derivatives_zero_has_one_value_on_its_original_connected_material_horizon A Z zs dz
 let base:C:=Classical.choice inferInstance
 exact ⟨Z base,fun i y hy=>(zread i y hy).symm.trans (constant _ base)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_original_Einstein_Maxwell_end_has_a_single_angularly_constant_native_balance_read_from_its_own_quadratic_lapse_and_material_drift
