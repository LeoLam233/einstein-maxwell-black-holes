import TOD4_GRAPH_FACE_ACTUAL_BOOST_TAYLOR_PARITY_R4
import TOD4_GRAPH_FACE_ACTUAL_FLAT_RADIAL_PRICE_R3
import C30RTod5TheActualBalancedTwoNullMetricHasItsUniformOwnNondegenerateNormalClockAndRadialLimitR4

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric TopologicalSpace
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- Actual one-direction Taylor estimates, with a single constant for
the entire compact family of normal line segments. They control both
the value and the first two radially scaled derivatives of the very
same smooth field. Here the zeroth and first jets are not presumed
constant between different material labels. -/
private theorem normalTaylorInOneActualDirection
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set V) (KC : IsCompact K) (R : ℝ) (RP : 0<R) (v : V)
    (O : Opens V) (f : V→ℝ) (h : ContDiffOn ℝ ∞ f O)
    (stay : ∀ y∈K,∀ t∈Icc (0:ℝ) R,y+t • v∈O) :
    let a (x : V) := fderiv ℝ f x v
    let b (x : V) := fderiv ℝ a x v
    ∃ B≥0,∀ y∈K,∀ t∈Icc (0:ℝ) R,
      |a (y+t • v)|≤B ∧ |b (y+t • v)|≤B ∧
      |a (y+t • v)-a y|≤B*t ∧
      |f (y+t • v)-f y-t*a y|≤B*t^2 := by
  intro a b
  let γ (p : ℝ×V) : V := p.2+p.1 • v
  let Q : Set V := γ '' (Icc (0:ℝ) R×ˢK)
  have γC : Continuous γ := continuous_snd.add (continuous_fst.smul continuous_const)
  have QC : IsCompact Q := (isCompact_Icc.prod KC).image γC
  have QO : Q⊆O := by
    rintro _ ⟨⟨t,y⟩,hy,rfl⟩
    exact stay y hy.2 t hy.1
  have ha : ContDiffOn ℝ ∞ a O := (h.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ ∞ b O := (ha.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const
  obtain ⟨aB,ab⟩ := QC.bddAbove_image ((ha.continuousOn.mono QO).abs)
  obtain ⟨bB,bb⟩ := QC.bddAbove_image ((hb.continuousOn.mono QO).abs)
  let B := max (max aB bB) 0
  have B0 : 0≤B := le_max_right _ _
  have A (y : V) (Y : y∈K) (t : ℝ) (T : t∈Icc (0:ℝ) R) : |a (y+t • v)|≤B :=
    (ab (mem_image_of_mem _ ⟨(t,y),⟨T,Y⟩,rfl⟩)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have C (y : V) (Y : y∈K) (t : ℝ) (T : t∈Icc (0:ℝ) R) : |b (y+t • v)|≤B :=
    (bb (mem_image_of_mem _ ⟨(t,y),⟨T,Y⟩,rfl⟩)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have vm (t : ℝ) (T : t∈Icc (0:ℝ) R) (s : ℝ) (S : s∈Icc (0:ℝ) 1) :
      s*t∈Icc (0:ℝ) R :=
    ⟨mul_nonneg S.1 T.1,(mul_le_of_le_one_left T.1 S.2).trans T.2⟩
  have path (y : V) (t s : ℝ) :
      HasDerivAt (fun q : ℝ=>y+(q*t) • v) (t • v) s := by
    have z : HasDerivAt (fun q : ℝ=>q*t) t s := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const t
    exact (z.smul_const v).const_add y
  have gain (y : V) (Y : y∈K) (t : ℝ) (T : t∈Icc (0:ℝ) R) :
      |a (y+t • v)-a y|≤B*t := by
    let u (s : ℝ) := a (y+(s*t) • v)
    let w (s : ℝ) := t*b (y+(s*t) • v)
    have D (s : ℝ) (S : s∈Icc (0:ℝ) 1) : HasDerivAt u (w s) s := by
      have ac := ha.contDiffAt (O.isOpen.mem_nhds (stay y Y _ (vm t T s S)))
      have d := (ac.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (path y t s)
      change HasDerivAt (fun q : ℝ=>a (y+(q*t) • v)) (fderiv ℝ a (y+(s*t) • v) (t • v)) s at d
      simpa only [map_smul,smul_eq_mul,u,w,b] using d
    have W (s : ℝ) (S : s∈Ico (0:ℝ) 1) : ‖w s‖≤B*t := by
      rw [Real.norm_eq_abs]
      change |t*b (y+(s*t) • v)|≤B*t
      rw [abs_mul,abs_of_nonneg T.1,mul_comm B t]
      exact mul_le_mul_of_nonneg_left (C y Y _ (vm t T s ⟨S.1,S.2.le⟩)) T.1
    have L := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=u) (fun s S=>(D s S).hasDerivWithinAt) W
    simpa only [u,one_mul,zero_mul,zero_smul,add_zero,Real.norm_eq_abs] using L
  refine ⟨B,B0,fun y Y t T=>⟨A y Y t T,C y Y t T,gain y Y t T,?_⟩⟩
  let u (s : ℝ) := f (y+(s*t) • v)-(s*t)*a y
  let w (s : ℝ) := t*(a (y+(s*t) • v)-a y)
  have D (s : ℝ) (S : s∈Icc (0:ℝ) 1) : HasDerivAt u (w s) s := by
    have fc := h.contDiffAt (O.isOpen.mem_nhds (stay y Y _ (vm t T s S)))
    have fc' := (fc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (path y t s)
    have p : HasDerivAt (fun q : ℝ=>q*t) t s := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const t
    have d := fc'.sub (p.mul_const (a y))
    change HasDerivAt u (fderiv ℝ f (y+(s*t) • v) (t • v)-t*a y) s at d
    simpa only [map_smul,smul_eq_mul,a,w,mul_sub] using d
  have W (s : ℝ) (S : s∈Ico (0:ℝ) 1) : ‖w s‖≤B*t^2 := by
    rw [Real.norm_eq_abs]
    change |t*(a (y+(s*t) • v)-a y)|≤B*t^2
    rw [abs_mul,abs_of_nonneg T.1,show B*t^2=t*(B*t) by ring]
    apply mul_le_mul_of_nonneg_left _ T.1
    exact (gain y Y _ (vm t T s ⟨S.1,S.2.le⟩)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left T.1 S.2.le) B0)
  have E := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=u) (fun s S=>(D s S).hasDerivWithinAt) W
  rw [Real.norm_eq_abs] at E
  have left : u 1-u 0=f (y+t • v)-f y-t*a y := by
    simp only [u,one_mul,zero_mul,zero_smul,add_zero,zero_mul,sub_zero]
    ring
  exact left ▸ E

private theorem sameActualBoostFirstNormalDerivativeVanishing
    (axis : Ix4→SpaceTimeModel) (scale : ℝ) (sp : 1<scale)
    (A : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (axes : ∀ i,A (axis i)=actualFaceBoostScalar scale i • axis i)
    (O : Opens SpaceTimeModel) (y : SpaceTimeModel) (yo : y∈O) (Ay : A y=y)
    (f : SpaceTimeModel→ℝ) (h : ContDiffOn ℝ ∞ f O)
    (i j r : Ix4)
    (inv : f=ᶠ[𝓝 y] (fun x=>actualFaceBoostScalar scale i*actualFaceBoostScalar scale j*f (A x)))
    (even : actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1)
    (odd : actualGraphFaceMetricSign r= -1) :
    fderiv ℝ f y (axis r)=0 := by
  let c : ℝ := actualFaceAxisWord axis [r] f y
  have eq := actualFace_axisWord_from_diagonal_germ axis [r] f
    (actualFaceBoostScalar scale i*actualFaceBoostScalar scale j) A (actualFaceBoostScalar scale)
    axes O h y yo Ay inv
  have b : c=((i::j::[r]).map (actualFaceBoostScalar scale)).prod*c := by
    simpa only [c,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc] using eq
  have v := actualFace_boost_invariant_coefficient_even scale c sp (i::j::[r]) b
  have zero : c= -c := by
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      ←mul_assoc,even,one_mul,odd,neg_one_mul] using v
  exact (by linarith only [zero] : c=0)

/-- For the very same physical signed null normal chart, the actual
positive stationary return is enough to remove the normal linear
errors in every normal-normal and screen-screen entry. Each true mixed
entry vanishes at zero and has its real linear Taylor price. This
keeps both radially scaled derivative prices, in the material angle
chart; it does not infer them from uniform C⁰ convergence. -/
theorem c30rTod5_the_same_original_positive_boost_and_two_null_axes_give_the_balanced_metric_normal_quadratic_mixed_linear_and_radial_derivative_prices
    (axis : Ix4→SpaceTimeModel) (scale : ℝ) (sp : 1<scale)
    (A : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (axes : ∀ i,A (axis i)=actualFaceBoostScalar scale i • axis i)
    (O : Opens SpaceTimeModel) (K : Set SpaceTimeModel) (KC : IsCompact K)
    (R : ℝ) (RP : 0<R) (G : Cov2)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O)
    (fixed : ∀ y∈K,A y=y)
    (returnRead : ∀ y∈K,∀ i j,(fun z=>G z i j)=ᶠ[𝓝 y]
      (fun z=>actualFaceBoostScalar scale i*actualFaceBoostScalar scale j*G (A z) i j))
    (stay : ∀ y∈K,∀ t∈Icc (0:ℝ) R,y+t • (axis 0+axis 1)∈O)
    (zeroMixed : ∀ y∈K,∀ i j,actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→G y i j=0) :
    let e := axis 0+axis 1
    ∀ i j : Ix4,∃ C≥0,∀ y∈K,∀ t∈Icc (0:ℝ) R,
      let z := y+t • e
      let f := fun z=>G z i j
      let a := fun z=>fderiv ℝ f z e
      let b := fun z=>fderiv ℝ a z e
      |t^2*b z|≤C*t^2 ∧
      (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1→
        |f z-f y|≤C*t^2∧|t*a z|≤C*t^2) ∧
      (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→
        |f z|≤C*t∧|t*a z|≤C*t) := by
  intro e i j
  let f (z : SpaceTimeModel) := G z i j
  let a (z : SpaceTimeModel) := fderiv ℝ f z e
  let b (z : SpaceTimeModel) := fderiv ℝ a z e
  obtain ⟨B,B0,Q⟩ := normalTaylorInOneActualDirection K KC R RP e O f (smooth i j) stay
  let C := B*(R+1)
  have BC : B≤C := by dsimp only [C]; nlinarith only [mul_nonneg B0 RP.le]
  refine ⟨C,B0.trans BC,?_⟩
  intro y Y t T z f₀ a₀ b₀
  have Z : y∈O := by simpa only [zero_smul,add_zero] using stay y Y 0 ⟨le_rfl,RP.le⟩
  obtain ⟨A1,B2,D1,D2⟩ := Q y Y t T
  change |a z-a y|≤B*t at D1
  change |f z-f y-t*a y|≤B*t^2 at D2
  change (|t^2*b z|≤C*t^2) ∧
    (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j=1→
      |f z-f y|≤C*t^2∧|t*a z|≤C*t^2) ∧
    (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j≠1→
      |f z|≤C*t∧|t*a z|≤C*t)
  have rr : 0≤t^2 := sq_nonneg t
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg rr,mul_comm C (t^2)]
    exact mul_le_mul_of_nonneg_left (B2.trans BC) rr
  · intro E
    have a0 : a y=0 := by
      change fderiv ℝ f y (axis 0+axis 1)=0
      rw [map_add,
        sameActualBoostFirstNormalDerivativeVanishing axis scale sp A axes O y Z (fixed y Y) f (smooth i j)
          i j 0 (returnRead y Y i j) E (by simp [actualGraphFaceMetricSign]),
        sameActualBoostFirstNormalDerivativeVanishing axis scale sp A axes O y Z (fixed y Y) f (smooth i j)
          i j 1 (returnRead y Y i j) E (by change actualGraphFaceMetricSign ((0:Ix3).succ) = -1; rfl),zero_add]
    rw [a0,mul_zero,sub_zero] at D2
    rw [a0,sub_zero] at D1
    refine ⟨D2.trans (mul_le_mul_of_nonneg_right BC rr),?_⟩
    rw [abs_mul,abs_of_nonneg T.1]
    exact (mul_le_mul_of_nonneg_left D1 T.1).trans (by rw [show t*(B*t)=B*t^2 by ring]; exact mul_le_mul_of_nonneg_right BC rr)
  · intro E
    have zy : f y=0 := zeroMixed y Y i j E
    have Az : |a y|≤B := by simpa only [zero_smul,add_zero] using (Q y Y 0 ⟨le_rfl,RP.le⟩).1
    have f' : |f z-t*a y|≤B*t^2 := by rwa [zy,sub_zero] at D2
    have zsplit : f z=(f z-t*a y)+t*a y := by ring
    have tC : B*t^2+B*t≤C*t := by
      have T' : B*t≤B*R := mul_le_mul_of_nonneg_left T.2 B0
      calc
        _=t*(B*t+B) := by ring
        _≤t*(B*R+B) := mul_le_mul_of_nonneg_left (add_le_add T' le_rfl) T.1
        _=C*t := by dsimp only [C]; ring
    constructor
    · rw [zsplit]
      refine (abs_add_le _ _).trans ((add_le_add f' ?_).trans tC)
      rw [abs_mul,abs_of_nonneg T.1,mul_comm B t]
      exact mul_le_mul_of_nonneg_left Az T.1
    · rw [abs_mul,abs_of_nonneg T.1,mul_comm C t]
      exact mul_le_mul_of_nonneg_left (A1.trans BC) T.1

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_original_positive_boost_and_two_null_axes_give_the_balanced_metric_normal_quadratic_mixed_linear_and_radial_derivative_prices
