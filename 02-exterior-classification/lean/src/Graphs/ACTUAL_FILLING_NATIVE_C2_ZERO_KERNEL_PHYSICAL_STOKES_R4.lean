import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_CURRENT_MULTIPLICATION
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_FIXED_MEAN_R7
import TOD4_MAXIMAL_LAPSE_EARLY_UPPER_R2

/-! The kernel of the compact graph linearization is tested
with its own genuine C² height and native C¹ current. The
physical Stokes identity has no boundary and does not first
replace the height by a smooth solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [PreconnectedSpace B]

set_option maxHeartbeats 2900000 in
theorem actualFilling_same_C2_linear_current_kernel_is_constant_on_connected_physical_base
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (w u : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (U : ContMDiff CutModel 𝓘(ℝ) 2 u) (w₀ : ∀ x,0<w x)
    (ell : ∀ p y,y∈(A.chart p).target→∀ v : SpaceModel,v≠0→
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i))
    (eq : (actualFillingNativeC2LinearCurrent A H HC he TC w u W U).samePhysicalDiv=0)
    (x₀ : B) :
    ∀ x,u x=u x₀ := by
  let J := actualFillingNativeC2LinearCurrent A H HC he TC w u W U
  let Q := J.multiplyC2 he u U
  let d := fun p i=>chartDirectional (endUnitAxis i) (u∘(A.chart p).symm)
  let EW := fun p y=>(∑ i : Ix3,d p i y*J.field p y i)
  have Jz (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) : J.writtenDiv p y=0 := by
    let x := (A.chart p).symm y
    have R := J.same_written_div_on_overlap p x x ⟨(A.chart p).map_target Y,A.memSource x⟩
    change J.writtenDiv p (A.chart p x)=J.samePhysicalDiv x at R
    change J.samePhysicalDiv=0 at eq
    rwa [(A.chart p).right_inv Y,eq,Pi.zero_apply] at R
  have QR (p x : B) (X : x∈(A.chart p).source) :
      Q.samePhysicalDiv x=EW p (A.chart p x) := by
    have yT := (A.chart p).map_source X
    have N := Q.same_written_div_on_overlap x p x ⟨A.memSource x,X⟩
    change Q.samePhysicalDiv x=Q.writtenDiv p (A.chart p x) at N
    rw [N,J.multiply_C2_same_written_product he u U p (A.chart p x) yT,Jz p _ yT,mul_zero,zero_add]
  have eC (p : B) : ContinuousOn (EW p) (A.chart p).target := by
    have C := actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) u U
    unfold EW
    refine continuousOn_finsetSum _ (fun i _=>?_ )
    exact ((C.fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).clm_apply
      contDiffOn_const).continuousOn.mul (J.diff p i).continuousOn
  have qC : Continuous Q.samePhysicalDiv := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := A.chart x
    have X := A.memSource x
    have G : Q.samePhysicalDiv=ᶠ[𝓝 x] fun y=>EW x (e y) :=
      (e.open_source.eventually_mem X).mono (fun y Y=>QR x y Y)
    have C : ContinuousOn (fun y=>EW x (e y)) e.source :=
      (eC x).comp e.continuousOn e.mapsTo
    exact (C.continuousAt (e.open_source.mem_nhds X)).congr G.symm
  have E (p : B) (y : SpaceModel) :
      EW p y = w ((A.chart p).symm y)*
        (∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*d p j y*d p i y) := by
    unfold EW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _=>?_ )
    change d p i y*(w ((A.chart p).symm y)*((H.metric p y)⁻¹).mulVec (fun j=>d p j y) i)=_
    rw [Matrix.mulVec,dotProduct]
    rw [←mul_assoc,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    ring
  have energy (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      0≤EW p y ∧ ((∃ i,d p i y≠0)→0<EW p y) := by
    let z : SpaceModel := WithLp.toLp 2 (fun i=>d p i y)
    rw [E]
    by_cases Z : z=0
    · have D (i : Ix3) : d p i y=0 := congrArg (fun v : SpaceModel=>v i) Z
      simp [D]
    · have q := mul_pos (w₀ ((A.chart p).symm y)) (ell p y Y z Z)
      exact ⟨q.le,fun _=>q⟩
  have q0 (x : B) : 0≤Q.samePhysicalDiv x := by
    rw [QR x x (A.memSource x)]
    exact (energy x _ ((A.chart x).map_source (A.memSource x))).1
  obtain ⟨qI,qZ⟩ := actualFilling_physical_C1_current_same_fixed_mean_zero A Q he
  have qall (x : B) : Q.samePhysicalDiv x=0 :=
    zero_nonnegative_integral_on_open_pointwise A.volume univ isOpen_univ MeasurableSet.univ
      Q.samePhysicalDiv (fun O OO n=>(actualGraph_physical_atlas_open_positive A O OO n).ne') qC q0
      (by rwa [integrableOn_univ]) (by rwa [setIntegral_univ]) x (mem_univ x)
  have grad (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (i : Ix3) : d p i y=0 := by
    by_contra N
    have h := (energy p y Y).2 ⟨i,N⟩
    have z := QR p ((A.chart p).symm y) ((A.chart p).map_target Y)
    rw [(A.chart p).right_inv Y,qall] at z
    exact h.ne' z.symm
  have Loc (x : B) : u=ᶠ[𝓝 x] fun _=>u x := by
    let e := A.chart x
    let y := e x
    let v := u∘e.symm
    have X := A.memSource x
    have yt := e.map_source X
    obtain ⟨r,r₀,hR⟩ := Metric.isOpen_iff.mp e.open_target y yt
    have vd := actualFilling_written_scalar_C2_on_same_chart e (he x) u U
    have D (a : SpaceModel) (Y : a∈ball y r) : HasFDerivAt v (0 : SpaceModel→L[ℝ]ℝ) a := by
      have Z := ((vd.contDiffAt (e.open_target.mem_nhds (hR Y))).differentiableAt
        (by norm_num)).hasFDerivAt
      have z : fderiv ℝ v a=0 := by
        ext b
        conv_lhs => rw [←sum_smul_endUnitAxis b,map_sum]
        simp only [map_smul,_root_.zero_apply]
        exact Finset.sum_eq_zero (fun i _=>by
          change b i • d x i a=0
          rw [grad x a (hR Y) i,smul_zero])
      rwa [z] at Z
    let O := e.source∩e ⁻¹' ball y r
    have Os : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    filter_upwards [Os.eventually_mem (show x∈O from ⟨X,mem_ball_self r₀⟩)] with z Z
    have bound (a : SpaceModel) (A : a∈ball y r) : ‖fderiv ℝ v a‖≤(0:ℝ) := by
      rw [(D a A).fderiv,norm_zero]
    have R := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun a A=> (D a A).differentiableAt) bound
      (convex_ball y r) (mem_ball_self r₀) Z.2
    have J₀ : v (e z)=v y := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by simpa only [zero_mul] using R) (norm_nonneg _)))
    change u (e.symm (e z))=u (e.symm (e x)) at J₀
    rwa [e.left_inv Z.1,e.left_inv X] at J₀
  let Z := {x : B | u x=u x₀}
  have zC : IsClosed Z := isClosed_eq U.continuous continuous_const
  have zO : IsOpen Z := isOpen_iff_mem_nhds.mpr (fun x hx=>by
    filter_upwards [Loc x] with y h
    exact h.trans hx)
  have ZU : Z=univ := (show IsClopen Z from ⟨zC,zO⟩).eq_univ ⟨x₀,rfl⟩
  intro x
  have P : x∈Z := by rw [ZU]; exact mem_univ _
  exact P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_C2_linear_current_kernel_is_constant_on_connected_physical_base
