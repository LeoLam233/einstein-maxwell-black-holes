import integration_tod3.SpinActualParallelScalarConnected
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! Propagation of the same smooth squared amplitude on a physical
connected half. Only genuine local charts and the scalar equation
dU=2 U E_+ are used; no choice of spin frame over the whole half. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_local_parallel_scalar_convex_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (Wc : Convex ℝ W) (u : E→ℝ) (A : E→E→ℝ)
    (Ac : ∀ v,ContinuousOn (fun x=>A x v) W)
    (ud : ∀ x∈W,DifferentiableAt ℝ u x)
    (D : ∀ x∈W,∀ v,(fderiv ℝ u x) v=A x v*u x)
    {x y : E} (hx : x∈W) (hy : y∈W) : u y=0 ↔ u x=0 := by
  let v := y-x
  let l := fun t : ℝ=>x+t • v
  let clamp := fun t : ℝ=>max 0 (min 1 t)
  let c := fun t=>A (l (clamp t)) v
  have lC : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have ll (t : ℝ) : HasDerivAt l v t := by
    simpa only [l,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have ir : uIcc (0:ℝ) 1=Icc 0 1 := uIcc_of_le zero_le_one
  have lm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : l t∈W := by
    have K := Wc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [l,v,smul_sub,sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc] using K
  have clampC : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have clampI (t : ℝ) : clamp t∈Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have cC : Continuous c := continuousOn_univ.mp ((Ac v).comp (lC.comp clampC).continuousOn
    (fun t _=>lm _ (clampI t)))
  have d (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (u ∘ l) (c t*u (l t)) t := by
    rw [ir] at ht
    have L := (ud _ (lm t ht)).hasFDerivAt.comp_hasDerivAt t (ll t)
    have cl : clamp t=t := by unfold clamp; rw [min_eq_right ht.2,max_eq_right ht.1]
    rw [show c t=A (l t) v from by unfold c; rw [cl]]
    rwa [D _ (lm t ht) v] at L
  have l0 : l 0=x := by simp [l]
  have l1 : l 1=y := by simp [l,v]
  have h := actual_parallel_scalar_path_interval cC d
  change u (l 1)=u (l 0)*Real.exp (∫ t in (0:ℝ)..1,c t) at h
  rw [l0,l1] at h
  rw [h,mul_eq_zero]
  exact or_iff_left (Real.exp_ne_zero _)

def actualNativeElectricCoefficient (h : SpatialCov2) (E : SpaceModel→Tangent)
    (x w : SpaceModel) : ℝ :=
  2*∑ j,(w j)*(((actualSpinCoframe (h x)).transpose).mulVec (E x)) j

theorem actual_native_parallel_amplitude_axis_to_true_direction
    (h : SpatialCov2) (E : SpaceModel→Tangent) (U : SpaceModel→ℝ) (x : SpaceModel)
    (sy : ∀ a b,h x a b=h x b a) (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (D : actualNativeFrameD h U x=(2*U x) • E x) (w : SpaceModel) :
    (fderiv ℝ U x) w=actualNativeElectricCoefficient h E x w*U x := by
  let C := (actualSpinCoframe (h x)).transpose
  let d := fun j=>normCutSpatialPartial U x j
  have F := congrArg (Matrix.mulVec C) D
  change C.mulVec ((actualSpinFrame (h x)).transpose.mulVec d)=C.mulVec ((2*U x) • E x) at F
  have Q := (actual_spin_coframe_dual_exact (h x) sy po).2
  unfold C at F
  rw [Matrix.mulVec_mulVec,←Matrix.transpose_mul,Q,Matrix.transpose_one,Matrix.one_mulVec,
    Matrix.mulVec_smul] at F
  change d=(2*U x) • C.mulVec (E x) at F
  nth_rw 1 [←sum_smul_endUnitAxis w]
  rw [map_sum]
  have a (j : Ix3) : (fderiv ℝ U x) (w j • endUnitAxis j)=w j*d j := by rw [map_smul]; rfl
  simp only [a,F,Pi.smul_apply,smul_eq_mul,actualNativeElectricCoefficient]
  change (∑ j : Ix3,w j*(2*U x*(C.mulVec (E x)) j))=_
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_native_electric_coefficient_continuous_on
    (O : Set SpaceModel) (h : SpatialCov2) (E : SpaceModel→Tangent) (w : SpaceModel)
    (H : ∀ j k,ContDiffOn ℝ ∞ (fun x=>h x j k) O)
    (sy : ∀ x∈O,∀ j k,h x j k=h x k j)
    (po : ∀ x∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (Ec : ∀ j,ContinuousOn (fun x=>E x j) O) :
    ContinuousOn (fun x=>actualNativeElectricCoefficient h E x w) O := by
  obtain ⟨C,_⟩ := actual_native_spin_frames_smooth O h H sy po
  have Q (j : Ix3) : ContinuousOn (fun x=>(∑ k : Ix3,actualSpinCoframe (h x) k j*E x k)) O :=
    continuousOn_finsetSum _ (fun k _=>(C k j).continuousOn.mul (Ec k))
  exact (continuousOn_finsetSum _ (fun j _=>(Q j).const_mul (w j))).const_mul 2

theorem actual_physical_smooth_square_amplitude_zero_propagates
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    (A : ActualSpatialMetricAtlas M) (U : M→ℝ)
    (Uc : Continuous U) (Un : ∀ x,0≤U x)
    (Us : ∀ p,ContDiffOn ℝ ∞ (U ∘ (A.chart p).symm) (A.chart p).target)
    (E : M→SpaceModel→Tangent)
    (Ec : ∀ p j,ContinuousOn (fun x=>E p x j) (A.chart p).target)
    (sy : ∀ p x,x∈(A.chart p).target→∀ j k,A.metric p x j k=A.metric p x k j)
    (po : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (D : ∀ p x,x∈(A.chart p).target→
      actualNativeFrameD (A.metric p) (U ∘ (A.chart p).symm) x=
        (2*U ((A.chart p).symm x)) • E p x)
    (z : M) (zz : U z=0) :
    ∀ x,U x=0 := by
  refine (actual_parallel_scalar_connected_alternative U Uc Un ?_).elim id
    (fun P=>False.elim ((P z).ne' zz))
  intro x x0
  let e := A.chart x
  let y := e x
  have ym : y∈e.target := e.map_source (A.memSource x)
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp e.open_target _ ym
  let W := Metric.ball y r
  have wy : y∈W := Metric.mem_ball_self rp
  let Q := e.source∩e ⁻¹' W
  have Qo : IsOpen Q := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have xQ : x∈Q := ⟨A.memSource x,wy⟩
  let u := U ∘ e.symm
  let k := actualNativeElectricCoefficient (A.metric x) (E x)
  have H (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>A.metric x y i j) e.target :=
    A.metricSmooth x i j
  have kc (v : SpaceModel) : ContinuousOn (fun z=>k z v) W :=
    (actual_native_electric_coefficient_continuous_on e.target (A.metric x) (E x) v H
      (sy x) (po x) (Ec x)).mono hr
  have ud (z : SpaceModel) (hz : z∈W) : DifferentiableAt ℝ u z :=
    (((Us x) z (hr hz)).contDiffAt (e.open_target.mem_nhds (hr hz))).differentiableAt (by simp)
  have d (z : SpaceModel) (hz : z∈W) (v : SpaceModel) :
      (fderiv ℝ u z) v=k z v*u z :=
    actual_native_parallel_amplitude_axis_to_true_direction (A.metric x) (E x) u z
      (sy x z (hr hz)) (po x z (hr hz)) (D x z (hr hz)) v
  refine ⟨Q,Qo.mem_nhds xQ,?_⟩
  intro w hw
  have eq := (actual_local_parallel_scalar_convex_chart W (convex_ball _ _) u k kc ud d wy hw.2).2
  have zx : u y=U x := congrArg U (e.left_inv (A.memSource x))
  have zw : u (e w)=U w := congrArg U (e.left_inv hw.1)
  exact zw.symm.trans (eq (zx.trans x0))

#print axioms actual_local_parallel_scalar_convex_chart
#print axioms actual_native_parallel_amplitude_axis_to_true_direction
#print axioms actual_native_electric_coefficient_continuous_on
#print axioms actual_physical_smooth_square_amplitude_zero_propagates
end
end EMClassification.Tod3.SpinClifford