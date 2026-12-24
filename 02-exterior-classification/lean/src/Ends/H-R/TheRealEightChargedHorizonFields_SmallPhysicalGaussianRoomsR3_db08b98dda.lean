import C30RSeatEndsTheSameGenuineChargedGaussianAndOneScalarOnItsCountedAngularBodyProduceTheActualInvariantDriftAndItsNormInEveryOverlappingNativeRoomR2
import C30RTod5OneActualSmoothAngularIsometryWritesItsOwnConvexRoomsAndExactMetricTransitionsR5
import TOD4_CORNER_ACTUAL_LABEL_AREA_FROM_ORIGINAL_METRIC_R2
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "EC" => 𝓘(ℝ,LabelPlane)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

def chargedGenuineScreenGram {U:Set E}(A:ActualSmoothNHWrittenData U)(z:E):Y→L[ℝ]Y→L[ℝ]ℝ:=
 let p:=ContinuousLinearMap.fst ℝ ℝ ℝ;let q:=ContinuousLinearMap.snd ℝ ℝ ℝ
 (A.a z) • p.smulRight p+(A.b z) • (p.smulRight q+q.smulRight p)+(A.c z) • q.smulRight q

private theorem gramRead{U:Set E}(A:ActualSmoothNHWrittenData U)(z:E)(p q:Y):
 chargedGenuineScreenGram A z p q=chargedTrueScreenG A z p q:=by
 change A.a z*(p.1*q.1)+A.b z*(p.1*q.2+p.2*q.1)+A.c z*(p.2*q.2)=A.a z*p.1*q.1+A.b z*(p.1*q.2+p.2*q.1)+A.c z*p.2*q.2
 ring

/-- The measure used by compact Stokes has in each actual Einstein room its
own metric's square-root determinant; charts are shrunk to the radius where
both the physical Einstein and Maxwell equations are known. -/
theorem the_written_nonnegative_flux_of_one_genuine_charged_horizon_may_use_a_single_finite_measure_from_its_own_complete_family_of_original_screen_cells
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]:
 let F:=c30rTod5SamePhysicalProductAngles
 let K:=F.symm
 let e:=fun i:C=>c30rTod5PhysicalConvexAngularChart i ⟨Metric.ball (chartAt Y i i) (A i).d,Metric.isOpen_ball⟩
 ∃B:ActualOriginalAngleMetricAtlas C,B.chart=e ∧
   (∀i z,B.metric i z=actualNHScreenCov (A i).A.a (A i).A.b (A i).A.c (chargedGaussianAngleInjection (K z))) ∧
   (∀i z,z∈(e i).target↔K z∈Metric.ball (chartAt Y i i) (A i).d) ∧
   (∀i z,z∈(e i).target→B.realDensity i z=actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (chargedGaussianAngleInjection (K z)) ∧ 0<B.realDensity i z) ∧
   (∀i,ContMDiffOn PC EC ∞ (e i) (e i).source) ∧
   (∀i,ContMDiffOn EC PC ∞ (e i).symm (e i).target) ∧
   ∃μ:Measure C,IsFiniteMeasure μ ∧ ∀i,μ.restrict (e i).source=(B.localMeasure i).restrict (e i).source:=by
 intro F K e
 let c:=fun i:C=>chartAt Y i
 let L:=chargedGaussianAngleInjection
 let G:=fun (i:C)(z:LabelPlane)=>actualNHScreenCov (A i).A.a (A i).A.b (A i).A.c (L (K z))
 have sub(i:C){z:Y}(h:z∈Metric.ball (c i i) (A i).d):z∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall h))
 have own(i:C):i∈(e i).source:=⟨⟨mem_chart_source _ _,Metric.mem_ball_self (A i).positive.2⟩,mem_univ _⟩
 have target(i:C)(z:LabelPlane):z∈(e i).target↔K z∈Metric.ball (c i i) (A i).d:=
   ⟨fun Z=>Z.2.1,fun Z=>⟨mem_univ _,Z,sub i Z⟩⟩
 have mem(i:C){z:Y}(y:z∈Metric.ball (c i i) (A i).d):
      L z∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have data:actualSingleNullCollarRead (L z)=(0,0,z):=by
     ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,data]
   have dp:=lt_of_lt_of_le (A i).positive.1 (A i).width
   exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall y)⟩
 have det(i:C)(z:LabelPlane):(G i z).det=gncScreenDet ((A i).A.a (L (K z))) ((A i).A.b (L (K z))) ((A i).A.c (L (K z))):=by
   rw [Matrix.det_fin_two]
   change (A i).A.a (L (K z))*(A i).A.c (L (K z))-(A i).A.b (L (K z))*(A i).A.b (L (K z))=(A i).A.a (L (K z))*(A i).A.c (L (K z))-(A i).A.b (L (K z))^2
   ring
 have cont(i:C):ContinuousOn (fun z=>Real.sqrt |(G i z).det|) (e i).target:=by
   intro z hz
   have op:IsOpen (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=(isOpen_Ioo.prod (isOpen_univ.prod (A i).op)).preimage actualSingleNullCollarRead.continuous
   have lk:ContinuousAt ((L:Y→E) ∘ (K:LabelPlane→Y)) z:=(L.continuous.comp K.continuous).continuousAt
   have ca(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f (originalChargedGaussianWrittenRoom (A i).δ (A i).O)):ContinuousAt (fun u=>f (L (K u))) z:=
     (show ContinuousAt f (L (K z)) from (fs.contDiffAt (op.mem_nhds (mem i (z:=K z) ((target i z).1 hz)))).continuousAt).comp (f:=((L:Y→E) ∘ (K:LabelPlane→Y))) lk
   simp_rw [det]
   exact (Real.continuous_sqrt.continuousAt.comp (((ca _ (A i).A.aC).mul (ca _ (A i).A.cC)).sub ((ca _ (A i).A.bC).pow 2)).abs).continuousWithinAt
 have basis(k:Fin 2):K (labelAxis k)=(if k=0 then ((1,0):Y) else (0,1)):=by fin_cases k <;> rfl
 have written(i:C)(z:LabelPlane):G i z=spherePairMatrix (chargedGenuineScreenGram (A i).A (L (K z))) K.toContinuousLinearMap:=by
   ext u v
   change _=chargedGenuineScreenGram (A i).A (L (K z)) (K (labelAxis u)) (K (labelAxis v))
   rw [gramRead,basis,basis]
   fin_cases u <;> fin_cases v <;> simp [G,actualNHScreenCov,chargedTrueScreenG]
 have trans(i k:C)(z:LabelPlane)(hz:z∈(e i).target)(zk:(e i).symm z∈(e k).source):
      let φ:LabelPlane→LabelPlane:=(e k)∘(e i).symm
      DifferentiableAt ℝ φ z ∧ G i z=(sphereTransitionMatrix (fderiv ℝ φ z)).transpose*G k (φ z)*sphereTransitionMatrix (fderiv ℝ φ z):=by
   intro φ
   let P:=chargedGaussianNativeAngularChange i k
   have si:= (target i z).1 hz
   have sk:(c i).symm (K z)∈(c k).source:=zk.1.1
   have sz:P (K z)∈Metric.ball (c k k) (A k).d:=zk.1.2
   have dc:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane i k (K z) (sub i si) sk
   have dP:DifferentiableAt ℝ P (K z):=dc.1.differentiableAt (by simp)
   have dz:HasFDerivAt φ (F.toContinuousLinearMap.comp ((fderiv ℝ P (K z)).comp K.toContinuousLinearMap)) z:=
     F.hasFDerivAt.comp z (dP.hasFDerivAt.comp z K.hasFDerivAt)
   have kφ:K (φ z)=P (K z):=F.symm_apply_apply _
   have dφ(q:LabelPlane):K (fderiv ℝ φ z q)=fderiv ℝ P (K z) (K q):=by rw [dz.fderiv];exact F.symm_apply_apply _
   have physical:=the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A i k (K z) si sk sz
   simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at physical
   refine ⟨dz.differentiableAt,?_⟩
   rw [written,written,←spherePairMatrix_comp]
   ext h l
   change chargedGenuineScreenGram _ _ (K (labelAxis h)) (K (labelAxis l))=
     chargedGenuineScreenGram _ (L (K (φ z))) (K (fderiv ℝ φ z (labelAxis h))) (K (fderiv ℝ φ z (labelAxis l)))
   rw [gramRead,gramRead,kφ,dφ,dφ]
   exact physical.2.2.1 _ _
 let B:ActualOriginalAngleMetricAtlas C:=⟨e,own,G,cont,trans⟩
 refine ⟨B,rfl,fun _ _=>rfl,target,?_,?_,?_,B.same_actual_label_area_exists⟩
 · intro i z hz
   have pd:=(A i).A.positive _ (mem i ((target i z).1 hz))
   change Real.sqrt |(G i z).det|=_ ∧ 0<Real.sqrt |(G i z).det|
   rw [det,abs_of_pos pd]
   exact ⟨rfl,Real.sqrt_pos.mpr pd⟩
 · intro i p hp
   have s:=((contMDiffOn_chart (I:=PC) (n:=∞) (x:=i)).contMDiffAt ((c i).open_source.mem_nhds hp.1.1))
   exact (((contMDiff_iff_contDiff.mpr F.contDiff : ContMDiff PC EC ∞ F).contMDiffAt).comp p s).contMDiffWithinAt
 · intro i z hz
   have s:=((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (sub i ((target i z).1 hz))))
   exact (s.comp z (contMDiff_iff_contDiff.mpr K.contDiff : ContMDiff EC PC ∞ K).contMDiffAt).contMDiffWithinAt
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_written_nonnegative_flux_of_one_genuine_charged_horizon_may_use_a_single_finite_measure_from_its_own_complete_family_of_original_screen_cells
