import C30RSeatEndsTheTrueMaterialDriftOfAZeroGravityEinsteinMaxwellHorizonActuallyFixesItsOwnSolenoidalDensityEverywhereIncludingInVacuumR2
import C30RSeatEndsTheSameVanishingMaxwellDefectOfAnActualDegenerateHorizonMakesItsOriginalWeightedChargeConstantAndItsNativeElectromagneticFluxExactR2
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

private def theSameMaterialMaxwellDataRestrictedToTheGenuineInnerRoom {U V:Set E}(A:ActualSmoothNHWrittenData U)(s:V⊆U):ActualSmoothNHWrittenData V:=
 ⟨A.ellV,A.h₁,A.h₂,A.a,A.b,A.c,A.ψ,A.ζ,A.ellC.mono s,A.h₁C.mono s,A.h₂C.mono s,A.aC.mono s,A.bC.mono s,A.cC.mono s,A.ψC.mono s,A.ζC.mono s,fun z hz=>A.positive z (s hz),fun z hz=>A.time z (s hz),fun z hz=>A.radial z (s hz)⟩

theorem the_material_drift_of_a_true_original_electrovac_horizon_kills_both_of_its_local_physical_Maxwell_scalars_in_every_genuine_angular_room
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ):
 let e:=fun i:C=>chartAt Y i
 let g:=fun i:C=>Γ ∘ (e i).symm

 let L:=chargedGaussianAngleInjection
 ∀i y,y∈Metric.ball (e i i) (A i).d→
 let B:=(A i).A;let w:=chargedNativePhysicalDriftVector B (g i) y
 fderiv ℝ (B.ψ ∘ L) y w=0 ∧ fderiv ℝ (actualNHScreenPhysicalMagnetism B.a B.b B.c B.ζ ∘ L) y w=0:=by
 classical
 intro e g L
 let O:=fun i:C=>Metric.ball (e i i) (A i).d
 let P:=chargedGaussianAngleProjection
 have tgt(i:C){y:Y}(hy:y∈O i):y∈(e i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C):ContDiffOn ℝ ∞ (g i) (O i):=by
   intro y hy
   exact (contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((e i).open_target.mem_nhds (tgt i hy))))).contDiffWithinAt
 have vanish:=one_actual_compact_degenerate_horizon_with_any_own_smooth_positive_solenoidal_density_has_zero_weighted_shear_and_zero_genuine_Maxwell_defect_in_every_actual_room A owns Γ gs gp pde
 have dg:=the_actual_material_Killing_drift_of_a_counted_degenerate_Einstein_Maxwell_end_preserves_its_own_genuine_positive_solenoidal_density_on_its_whole_compact_connected_angle A owns Γ gs gp pde
 intro i y hy Hroom W
 let R:=A i
 let V:=originalChargedGaussianWrittenRoom R.w (O i)
 let U:=originalChargedGaussianWrittenRoom R.δ R.O
 have op:IsOpen V:=(isOpen_Ioo.prod (isOpen_univ.prod Metric.isOpen_ball)).preimage actualSingleNullCollarRead.continuous
 have sub:V⊆U:=by intro z hz;exact ⟨⟨(neg_le_neg R.width).trans_lt hz.1.1,hz.1.2.trans_le R.width⟩,mem_univ _,R.ball (Metric.ball_subset_closedBall hz.2.2)⟩
 let B:=theSameMaterialMaxwellDataRestrictedToTheGenuineInnerRoom R.A sub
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
 let WΓ:=fun z=>v 0 z*p 0 z+v 1 z*p 1 z
 have em(z:E)(hz:z∈V):EinsteinMaxwellAt B.metric B.field z:=(R.equation z hz).1
 obtain ⟨gr,trace⟩:=the_physical_angular_divergence_equation_for_one_density_pays_the_exact_contracted_shear_on_the_entire_written_gaussian_room_of_its_original_horizon B op Metric.isOpen_ball proj axis (owns i).2 (g i) (reg i) (pde i)

 let z:=L y
 have hz:z∈V:=axis hy
 have ax:axisRead 1 z=0:=by simp [z,L,chargedGaussianAngleInjection,axisRead,eAxis]
 let b:=trueChargedAngularBasis
 have xy:P z=y:=by ext <;> simp [P,z,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have basis(i:Fin 2):P (eAxis (actualNHScreenIx i))=b i:=by
   fin_cases i <;> ext <;> simp [P,b,trueChargedAngularBasis,actualNHScreenIx,chargedGaussianAngleProjection,axisRead,eAxis]
 have d(i':Fin 2):p i' z=fderiv ℝ (g i) y (b i'):=by
   have loc:DifferentiableAt ℝ (g i) (P z):=xy ▸ (((reg i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
   change fderiv ℝ (g i ∘ P) z (eAxis (actualNHScreenIx i'))=_
   rw [(loc.hasFDerivAt.comp z P.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,xy,basis]
 let η:=chargedNativePhysicalDriftOneForm B (g i) y
 have row(k:Fin 2):η (b k)=w k z:=by
   change fderiv ℝ (g i) y (b k)+g i y*chargedPhysicalDrift B z (b k)=p k z+g i (P z)*actualNHScreenOneForm B.h₁ B.h₂ k z
   rw [d,xy];fin_cases k <;> simp [b,trueChargedAngularBasis,chargedPhysicalDrift,chargedPhysicalPlaneForm,actualNHScreenOneForm]
 have dual:W=(v 0 z,v 1 z):=
   (the_sharp_and_the_norm_on_the_actual_restricted_screen_are_the_two_original_four_dimensional_screen_components_and_its_contraction B y η w row).1
 have flight(m:E→ℝ)(dm:DifferentiableAt ℝ m z):
    fderiv ℝ (m ∘ L) y W=∑k:Fin 2,v k z*D k m z:=by
   have ew:L W=v 0 z • eAxis 2+v 1 z • eAxis 3:=by rw [dual];rfl
   rw [(dm.hasFDerivAt.comp y L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,ew,map_add,map_smul,map_smul]
   simp only [Fin.sum_univ_two,smul_eq_mul,originalNHNativeAngularDerivative,chartPartial,actualNHScreenIx]
   rfl
 let β:=actualNHScreenPhysicalMagnetism B.a B.b B.c B.ζ
 have qpsi:DifferentiableAt ℝ B.ψ z:=(B.ψC.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
 have qβ:DifferentiableAt ℝ β z:=(B.screen_magnetic_scalar_smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
 have df:DifferentiableAt ℝ f z:=(gr.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
 have pos:0<f z:=gp _
 have law:=the_zero_original_Maxwell_defect_makes_the_weighted_charge_stationary_and_the_real_electromagnetic_current_the_derivative_of_its_two_weighted_potentials B op f gr z hz ax pos (em z hz).1 (em z hz).2.2 (vanish i y hy).2
 have ret:f ∘ L=g i:=by
   funext a
   change g i (P (L a))=g i a
   have id':P (L a)=a:=by ext <;>simp [P,L,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
   rw [id']
 have df0:fderiv ℝ (f ∘ L) y W=0:=ret.symm ▸ dg i y hy
 have clear(m:E→ℝ)(dm:DifferentiableAt ℝ m z)(C:∑k:Fin 2,v k z*D k (fun q=>f q*m q) z=0):
     fderiv ℝ (m ∘ L) y W=0:=by
   have ds:=(df.mul dm).hasFDerivAt
   have ff:=flight (fun q=>f q*m q) ds.differentiableAt
   have lhs:(fun q=>f q*m q) ∘ L=(f ∘ L)*(m ∘ L):=rfl
   have dfc:DifferentiableAt ℝ (f ∘ L) y:=df.comp y L.differentiableAt
   have dmc:DifferentiableAt ℝ (m ∘ L) y:=dm.comp y L.differentiableAt
   rw [lhs,(dfc.hasFDerivAt.mul dmc.hasFDerivAt).fderiv] at ff
   change (f (L y)*fderiv ℝ (m ∘ L) y W+m (L y)*fderiv ℝ (f ∘ L) y W)=_ at ff
   rw [df0,mul_zero,add_zero] at ff
   exact (mul_eq_zero.mp (ff.trans C)).resolve_left pos.ne'
 exact ⟨clear B.ψ qpsi law.2.2.1,clear β qβ law.2.2.2.1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_material_drift_of_a_true_original_electrovac_horizon_kills_both_of_its_local_physical_Maxwell_scalars_in_every_genuine_angular_room
