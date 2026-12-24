import C30RSeatEndsTheTrueFourDimensionalChargedLimitOfTheSameExtremeGaussianWriterIsOneIntrinsicRadialElectricAndAngularMagneticFormInAllItsOwnReceivingRoomsR3
import C30RSeatEndsTheActualCompleteMaterialActionOfEveryGenuineDegenerateEinsteinMaxwellHorizonPreservesItsOwnPhysicalElectricScalarAndOrientedMagneticTwoFormR8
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

/-- The *entire* four-dimensional leading Faraday form is invariant under
the constant angular part of the true corotation. The identities apply to
the model in any two actual receiving charts, not to just its electric scalar. -/
theorem the_actual_four_dimensional_gaussian_Faraday_limit_survives_every_true_global_material_angular_time_on_all_legs_of_any_two_original_receiving_charts
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t)):
 let Ψ:=actualOriginalChargedElectricScalar A
 let B:=actualOriginalChargedMagneticForm A
 (∀s x,∀(t r a b:ℝ)(u:TangentSpace PC x)(p q:ℝ)(v:TangentSpace PC x),
  let L:=mfderiv PC PC (fun z=>Φ (z,s)) x
  genuineIntrinsicMaterialFaraday Ψ B r (Φ (x,s)) a b (L u) p q (L v)=genuineIntrinsicMaterialFaraday Ψ B r x a b u p q v) ∧
 ∀s i k x,let y:=Φ (x,s);let e:=chartAt Y i;let f:=chartAt Y k
 x∈e.source→e x∈Metric.ball (e i) (A i).d→y∈f.source→f y∈Metric.ball (f k) (A k).d→
 ∀(t r a b:ℝ)(u:TangentSpace PC x)(p q:ℝ)(v:TangentSpace PC x),
  let L:=mfderiv PC PC (fun z=>Φ (z,s)) x
  chartB (A k).A.field (originalChargedNativePhaseVector (t,r,f y))
   (originalChargedNativePhaseVector (a,b,mfderiv PC PC f y (L u))) (originalChargedNativePhaseVector (p,q,mfderiv PC PC f y (L v)))=
  chartB (A i).A.field (originalChargedNativePhaseVector (t,r,e x))
   (originalChargedNativePhaseVector (a,b,mfderiv PC PC e x u)) (originalChargedNativePhaseVector (p,q,mfderiv PC PC e x v)):=by
 intro Ψ B
 obtain ⟨ss,readF⟩:=the_native_limiting_electric_scalar_is_smooth_on_its_actual_screen_and_its_full_Faraday_tensor_agrees_with_the_intrinsic_radial_electric_wedge_and_magnetic_area A (fun i=>(owns i).2)
 obtain ⟨psi,mag⟩:=the_complete_genuine_material_drift_flow_of_the_charged_zero_gravity_end_preserves_its_actual_electric_scalar_and_material_faraday_two_form A owns Γ gs gp pde W Φ read sm init ic grp
 have same(s:ℝ)(x:C)(r a b:ℝ)(u:TangentSpace PC x)(p q:ℝ)(v:TangentSpace PC x):
   let L:=mfderiv PC PC (fun z=>Φ (z,s)) x
   genuineIntrinsicMaterialFaraday Ψ B r (Φ (x,s)) a b (L u) p q (L v)=genuineIntrinsicMaterialFaraday Ψ B r x a b u p q v:=by
   intro L
   let f:=fun z:C=>Φ (z,s)
   have fs:ContMDiff PC PC ∞ f:=sm.comp (contMDiff_id.prodMk contMDiff_const)
   have ex:Ψ ∘ f=Ψ:=funext (psi s)
   have tr(w:TangentSpace PC x):mfderiv PC RModel Ψ (f x) (L w)=mfderiv PC RModel Ψ x w:=by
     have c:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=RModel) (g:=Ψ) (f:=f) x
       ((ss _).mdifferentiableAt (by simp)) ((fs _).mdifferentiableAt (by simp)) w
     rw [ex] at c;exact c.symm
   have tr'(w:TangentSpace PC x):mfderiv PC RModel Ψ (Φ (x,s)) (L w)=mfderiv PC RModel Ψ x w:=tr w
   have m:B (Φ (x,s)) (L u) (L v)=B x u v:=mag s x u v
   have e:Ψ (Φ (x,s))=Ψ x:=psi s x
   unfold genuineIntrinsicMaterialFaraday
   rw [m,tr' u,tr' v,e]
 constructor
 · intro s x t r a b u p q v;exact same s x r a b u p q v
 · intro s i k x y e f hx xb hy yb t r a b u p q v L
   exact (readF k y hy yb t r a b (L u) p q (L v)).trans ((same s x r a b u p q v).trans (readF i x hx xb t r a b u p q v).symm)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_four_dimensional_gaussian_Faraday_limit_survives_every_true_global_material_angular_time_on_all_legs_of_any_two_original_receiving_charts
