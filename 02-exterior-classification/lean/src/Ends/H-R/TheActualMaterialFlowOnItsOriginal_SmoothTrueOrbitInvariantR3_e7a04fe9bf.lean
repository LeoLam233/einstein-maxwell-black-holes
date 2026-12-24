import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
import C30RSeatEndsEachOriginalDegenerateEinsteinMaxwellHorizonRoomWithItsActualSolenoidalDensitySatisfiesTheFullMetricFlowVariationLawOfItsOwnPhysicalDriftR6
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

private theorem directional_of_orbit_constant
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(u:C→ℝ)
 (init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (same:∀t x,u (Φ (x,t))=u x)
 (i:C)(y:Ω)(tar:y∈(chartAt Ω i).target)(du:DifferentiableAt ℝ (u∘(chartAt Ω i).symm) y):
 let e:=chartAt Ω i
 let x:=e.symm y
 fderiv ℝ (u∘e.symm) y (mfderiv PC PC e x (W x))=0:=by
 intro e x
 let c:=fun t:ℝ=>Φ (x,t)
 have x0:c 0=x:=init x
 have dx:(c 0)∈e.source:=x0 ▸ e.map_target tar
 have ec:ContMDiffAt PC PC ∞ e (c 0):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds dx)
 have es:=(ec.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (curve x 0)
 have ed:HasDerivAt (e∘c) (mfderiv PC PC e (c 0) (((1:ℝ→L[ℝ]ℝ).smulRight (W (c 0))) 1)) 0:=(hasMFDerivAt_iff_hasFDerivAt.mp es).hasDerivAt
 change HasDerivAt (e∘c) (mfderiv PC PC e (c 0) ((1:ℝ) • W (c 0))) 0 at ed
 rw [one_smul,x0] at ed
 have at0:(e∘c) 0=y:=by change e (c 0)=_;rw [x0,e.right_inv tar]
 have hit:y=(e∘c) 0:=at0.symm
 have od:=HasFDerivAt.comp_hasDerivAt_of_eq (l:=u∘e.symm) (l':=fderiv ℝ (u∘e.symm) y) (f:=e∘c) (f':=mfderiv PC PC e x (W x)) 0 du.hasFDerivAt ed hit
 have nearby:∀ᶠ t:ℝ in 𝓝 0,c t∈e.source:=(curve x 0).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds dx)
 have equals:(u∘e.symm)∘(e∘c)=ᶠ[𝓝 0] fun _=>u x:=by
   filter_upwards [nearby] with t ht
   change u (e.symm (e (c t)))=u x
   rw [e.left_inv ht];exact same t x
 exact od.unique ((hasDerivAt_const (0:ℝ) (u x)).congr_of_eventuallyEq equals)

private theorem genuine_two_density_rows
 (F:Fin 2→Ω→ℝ)(g:Ω→ℝ)(x w:Ω)(d:ℝ)
 (gD:DifferentiableAt ℝ g x)(D:∀k,DifferentiableAt ℝ (F k) x)
 (zero:(∑k:Fin 2,fderiv ℝ (F k) x (trueChargedAngularBasis k))=0)
 (pay:∀k,F k x=d*(![w.1,w.2]:Fin 2→ℝ) k)(still:fderiv ℝ g x w=0):
 (∑k:Fin 2,fderiv ℝ (fun z=>g z*F k z) x (trueChargedAngularBasis k))=0:=by
 have wd: w=w.1 • (((1:ℝ),0):Ω)+w.2 • (((0:ℝ),1):Ω):=by ext <;>simp
 have h:=congrArg (fun v:Ω=>fderiv ℝ g x v) wd
 change (fderiv ℝ g x w)=_ at h
 rw [still,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
 have ex(k:Fin 2):fderiv ℝ (fun z=>g z*F k z) x=g x • fderiv ℝ (F k) x + F k x • fderiv ℝ g x:=(gD.hasFDerivAt.mul (D k).hasFDerivAt).fderiv
 simp only [Fin.sum_univ_two,trueChargedAngularBasis,Fin.isValue,if_true,(show (1:Fin 2)≠0 by decide),if_false] at zero ⊢
 rw [ex,ex,pay,pay]
 simp only [add_apply,smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 linear_combination g x*zero-d*h

/-- The derivative is taken in the genuine launch angular room.  The old
solenoidal equation is used on that same charge writer, and the first-order
multiplier term vanishes along its actual material trajectory. -/
theorem multiplying_the_actual_physical_zero_gravity_horizon_mass_current_by_any_smooth_scalar_constant_on_its_actual_material_orbits_preserves_its_true_angular_divergence
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C][PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)(init:∀x,Φ (x,0)=x)(curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
 (read:∀i x:C,x∈(chartAt Ω i).source→chartAt Ω i x∈Metric.ball (chartAt Ω i i) (A i).d→
 mfderiv PC PC (chartAt Ω i) x (W x)=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Ω i).symm) (chartAt Ω i x))
 (f:C→ℝ)(still:∀t x,f (Φ (x,t))=f x)
 (i:C)(z:Ω)(live:z∈Metric.ball (chartAt Ω i i) (A i).d)(smooth:DifferentiableAt ℝ (f∘(chartAt Ω i).symm) z):
 let e:=chartAt Ω i
 let F:=trueNativeGenuineHorizonAngularMassFlux (A i).A (Γ∘e.symm)
 (∑k:Fin 2,fderiv ℝ (fun y=>(f∘e.symm) y*F k y) z (trueChargedAngularBasis k))=0:=by
 intro e F
 let j₀:=chargedGaussianAngleInjection
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let d:=fun y:Ω=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (j₀ y)
 have tar:z∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall live))
 have dir:=directional_of_orbit_constant W Φ f init curve still i z tar smooth
 change fderiv ℝ (f∘e.symm) z (mfderiv PC PC e (e.symm z) (W (e.symm z)))=0 at dir
 have chartz:e (e.symm z)∈Metric.ball (e i) (A i).d:=(e.right_inv tar).symm ▸ live
 have vec:=read i (e.symm z) (e.map_target tar) chartz
 change mfderiv PC PC e (e.symm z) (W (e.symm z))=w (e (e.symm z)) at vec
 rw [e.right_inv tar] at vec
 have stillW:fderiv ℝ (f∘e.symm) z (w z)=0:=
   (congrArg (fun b:Ω=>fderiv ℝ (f∘e.symm) z b) vec.symm).trans dir
 have reg:=each_actual_charged_Gaussian_room_of_a_counted_zero_gravity_horizon_satisfies_the_full_Frechet_Killing_equation_for_its_own_density_drift A owns Γ gs gp pde i z live
 have wr:DifferentiableAt ℝ w z:=reg.2.1.differentiableAt (by simp)
 have screen: j₀ z∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have co:actualSingleNullCollarRead (j₀ z)=(0,0,z):=by ext <;>simp [j₀,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,co]
   have d0:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   exact ⟨⟨neg_lt_zero.mpr d0,d0⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall live)⟩
 have rG:=reg.1
 let g:=fun y:Ω=>originalChargedAngularGram (A i).A (j₀ y)
 have rg:ContDiffAt ℝ ∞ g z:=rG
 let aa:=fun y:Ω=>g y (1,0) (1,0)
 let bb:=fun y:Ω=>g y (1,0) (0,1)
 let cc:=fun y:Ω=>g y (0,1) (0,1)
 have aR:ContDiffAt ℝ ∞ aa z:=(rg.clm_apply contDiffAt_const).clm_apply contDiffAt_const
 have bR:ContDiffAt ℝ ∞ bb z:=(rg.clm_apply contDiffAt_const).clm_apply contDiffAt_const
 have cR:ContDiffAt ℝ ∞ cc z:=(rg.clm_apply contDiffAt_const).clm_apply contDiffAt_const
 have identity(y:Ω):gncScreenDet ((A i).A.a (j₀ y)) ((A i).A.b (j₀ y)) ((A i).A.c (j₀ y))=aa y*cc y-bb y^2:=by
   dsimp only [aa,bb,cc,g];simp [originalChargedAngularGram_apply,chargedTrueScreenG,gncScreenDet]
 have dt:=((owns i).1.2.2.2.2.2 (j₀ z) screen).2
 have pos':0<aa z*cc z-bb z^2:=(identity z) ▸ dt
 have dR:DifferentiableAt ℝ d z:=by
   have eq:d=(fun y=>Real.sqrt (aa y*cc y-bb y^2)):=funext (fun y=>congrArg Real.sqrt (identity y))
   rw [eq]
   exact (((aR.mul cR).sub (bR.pow 2)).differentiableAt (by simp)).sqrt pos'.ne'
 apply genuine_two_density_rows F (f∘e.symm) z (w z) (d z) smooth _ (pde i z live) _ stillW
 · intro k;fin_cases k
   · change DifferentiableAt ℝ (fun y=>d y*(w y).1) z
     exact dR.mul (differentiableAt_fst.comp z wr)
   · change DifferentiableAt ℝ (fun y=>d y*(w y).2) z
     exact dR.mul (differentiableAt_snd.comp z wr)
 · intro k;rfl
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.multiplying_the_actual_physical_zero_gravity_horizon_mass_current_by_any_smooth_scalar_constant_on_its_actual_material_orbits_preserves_its_true_angular_divergence
