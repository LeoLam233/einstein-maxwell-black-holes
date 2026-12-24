import integration_tod3.RecoveryActualStaticSameMetricBlock
import integration_tod3.RecoveryActualLapseHessianInNormalCoordinates

/-! The same actual 4D static metric has spatial Ricci
Ric_h−Hess_h(N)/N. This normal-chart proof reads each of
its true Christoffel derivatives on the original product. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000

theorem actual_recovery_same_static_spatial_Ricci_at_written_normal_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (N : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (ns : ContDiffOn ℝ ∞ N Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Np : ∀ y∈Ω,0<N y) (z : SpaceTimeModel) (hz : actualRecoveryProductSpace z∈Ω)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) (actualRecoveryProductSpace z) d=0)
    (i j : Ix3) :
    let x := actualRecoveryProductSpace z
    ricci (actualRecoveryStaticWritten (fun y=>N y^2) h) z i.succ j.succ=
      spatialNativeRicci h x i j-actualRecoveryCovariantHessian h N x i j/N x := by
  intro x
  let L := fun y=>N y^2
  let G := actualRecoveryStaticWritten L h
  let Γ := actualNativeSpinGamma h
  let Q := fun k y=>actualRecoveryLogDifferentialAxis N y k/N y
  have gz : ∀ᶠ w in 𝓝 z,actualRecoveryProductSpace w∈Ω :=
    actualRecoveryProductSpace.continuous.continuousAt (O.mem_nhds hz)
  have ns₂ (y : SpaceModel) (hy : y∈Ω) : ContDiffAt ℝ 2 N y :=
    (ns.contDiffAt (O.mem_nhds hy)).of_le (by simp)
  have inO (w : SpaceTimeModel) (hw : actualRecoveryProductSpace w∈Ω) (a b c : Ix4) :
      christoffel G w a b c=actualRecoveryStaticGammaWord L h (actualRecoveryProductSpace w) a b c :=
    actual_recovery_static_true_Christoffels L h w (pow_ne_zero _ (Np _ hw).ne')
      (actual_native_spin_h_det_unit _ (sy _ hw) (po _ hw))
      (((ns₂ _ hw).differentiableAt (by simp)).pow 2)
      (fun i j=>((hs i j).contDiffAt (O.mem_nhds hw)).differentiableAt (by simp))
      ((O.eventually_mem hw).mono fun y hy=>sy y hy) a b c
  have Qw (w : SpaceTimeModel) (hw : actualRecoveryProductSpace w∈Ω) (k : Ix3) :
      actualRecoveryLogDifferentialAxis L (actualRecoveryProductSpace w) k/
        (2*L (actualRecoveryProductSpace w))=Q k (actualRecoveryProductSpace w) :=
    actual_lapse_square_log_slot_reads_same_rate N _ (Np _ hw).ne' ((ns₂ _ hw).differentiableAt (by simp)) k
  have a00 (w : SpaceTimeModel) (hw : actualRecoveryProductSpace w∈Ω) (k : Ix3) :
      christoffel G w 0 k.succ 0=Q k (actualRecoveryProductSpace w) :=
    (inO w hw 0 k.succ 0).trans (Qw w hw k)
  have zeroΓ (k : Ix3) : Γ k x=0 :=
    actual_native_h_connection_at_normal_jet_zero h x h0 k
  have dir0 : chartPartial (fun y=>christoffel G y 0 i.succ j.succ) z 0=0 := by
    have F : (fun y=>christoffel G y 0 i.succ j.succ)=ᶠ[𝓝 z](fun _=>0) :=
      gz.mono fun y hy=>inO y hy 0 i.succ j.succ
    unfold chartPartial
    rw [F.fderiv_eq]
    simp
  have qd (k : Ix3) : DifferentiableAt ℝ (Q k) x := by
    have nd : DifferentiableAt ℝ N x := (ns₂ x hz).differentiableAt (by simp)
    have inv := (hasDerivAt_inv (Np x hz).ne').comp_hasFDerivAt x nd.hasFDerivAt
    change DifferentiableAt ℝ (fun y=>normCutSpatialPartial N y k/N y) x
    simp_rw [div_eq_mul_inv]
    change DifferentiableAt ℝ ((fun y=>normCutSpatialPartial N y k)*((fun y : ℝ=>y⁻¹)∘N)) x
    exact (actual_normCutSpatialPartial_of_C2 N x (ns₂ x hz) k).mul inv.differentiableAt
  have dir1 : chartPartial (fun y=>christoffel G y 0 i.succ 0) z j.succ=
      normCutSpatialPartial (Q i) x j := by
    have F : (fun y=>christoffel G y 0 i.succ 0)=ᶠ[𝓝 z](Q i∘actualRecoveryProductSpace) :=
      gz.mono fun y hy=>a00 y hy i
    calc
      _=chartPartial (Q i∘actualRecoveryProductSpace) z j.succ :=
        congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A (eAxis j.succ)) F.fderiv_eq
      _=_ := (actual_recovery_product_scalar_written_partial (Q i) z (qd i) j).2
  have dirSp (a b c d : Ix3) :
      chartPartial (fun y=>christoffel G y a.succ b.succ c.succ) z d.succ=
        actualNativeSpinPartialMatrix (Γ b) d x a c := by
    let f := fun y=>Γ b y a c
    have F : (fun y=>christoffel G y a.succ b.succ c.succ)=ᶠ[𝓝 z](f∘actualRecoveryProductSpace) :=
      gz.mono fun y hy=>inO y hy a.succ b.succ c.succ
    have D : DifferentiableAt ℝ f x :=
      ((actual_native_spin_Gamma_smooth Ω O h hs sy po b a c).contDiffAt
        (O.mem_nhds hz)).differentiableAt (by simp)
    calc
      _=chartPartial (f∘actualRecoveryProductSpace) z d.succ :=
        congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A (eAxis d.succ)) F.fderiv_eq
      _=_ := (actual_recovery_product_scalar_written_partial f z D d).2
  have lower (k : Ix4) : christoffel G z k i.succ j.succ=0 := by
    refine Fin.cases ?_ (fun k=>?_) k
    · exact inO z hz 0 i.succ j.succ
    · exact (inO z hz k.succ i.succ j.succ).trans (congrFun (congrFun (zeroΓ i) k) j)
  have K (k b : Ix3) (a : Ix4) : christoffel G z k.succ b.succ a=0 := by
    refine Fin.cases ?_ (fun a=>?_) a
    · exact inO z hz k.succ b.succ 0
    · exact (inO z hz k.succ b.succ a.succ).trans (congrFun (congrFun (zeroΓ b) k) a)
  have lterm (k : Ix3) :
      (∑ l : Ix4,(christoffel G z k.succ k.succ l*christoffel G z l i.succ j.succ-
        christoffel G z k.succ j.succ l*christoffel G z l i.succ k.succ))=0 := by
    simp only [K,zero_mul,sub_zero,Finset.sum_const_zero]
  have zterm :
      (∑ l : Ix4,(christoffel G z 0 0 l*christoffel G z l i.succ j.succ-
        christoffel G z 0 j.succ l*christoffel G z l i.succ 0))= -(Q i x*Q j x) := by
    rw [Fin.sum_univ_succ]
    have S (l : Ix3) : christoffel G z 0 j.succ l.succ=0 :=
      inO z hz 0 j.succ l.succ
    simp only [lower,S,mul_zero,zero_mul,sub_zero,Finset.sum_const_zero,add_zero,zero_sub,a00 z hz]
    ring
  have R (k : Ix3) :
      actualNativeSpinPartialMatrix (Γ i) k x k j-actualNativeSpinPartialMatrix (Γ i) j x k k=
        actualNativeOriginalRiemannMatrix h k j x k i := by
    have f := actual_native_spin_Gamma_Riemann_matrix_read Ω O h x hz hs sy po k j i k
    have symΓ (b c a : Ix3) (y : SpaceModel) (hy : y∈Ω) : Γ b y a c=Γ c y a b := by
      change normCutIntrinsicGamma h y (endUnitAxis b) (endUnitAxis c) a=
        normCutIntrinsicGamma h y (endUnitAxis c) (endUnitAxis b) a
      rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
      have B : (fun z=>h z b c)=ᶠ[𝓝 y](fun z=>h z c b) :=
        (O.eventually_mem hy).mono fun z hz=>sy z hz b c
      have D (l : Ix3) : normCutSpatialPartial (fun z=>h z b c) y l=
          normCutSpatialPartial (fun z=>h z c b) y l :=
        congrArg (fun J : SpaceModel→L[ℝ]ℝ=>J (endUnitAxis l)) B.fderiv_eq
      apply Finset.sum_congr rfl
      intro l _
      rw [D l]
      ring
    have sm (b c d a : Ix3) : actualNativeSpinPartialMatrix (Γ b) d x a c=
        actualNativeSpinPartialMatrix (Γ c) d x a b := by
      have F : (fun y=>Γ b y a c)=ᶠ[𝓝 x](fun y=>Γ c y a b) :=
        (O.eventually_mem hz).mono fun y hy=>symΓ b c a y hy
      exact congrArg (fun J : SpaceModel→L[ℝ]ℝ=>J (endUnitAxis d)) F.fderiv_eq
    change actualNativeSpinMatrixCurvature Γ k j x k i=actualNativeOriginalRiemannMatrix h k j x k i at f
    rw [←f]
    unfold actualNativeSpinMatrixCurvature
    simp only [zeroΓ,zero_mul,sub_self,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,add_zero]
    rw [sm i j k k,sm i k j k]
  change ricci G z i.succ j.succ=_
  unfold ricci
  rw [Fin.sum_univ_succ,dir0,dir1,zterm]
  simp_rw [dirSp,lterm,add_zero,R]
  have T := actual_lapse_normal_Ricci_time_line_price N x (ns₂ x hz) (Np x hz).ne' i j
  change normCutSpatialPartial (Q i) x j+Q i x*Q j x=_ at T
  rw [actual_original_covariant_hessian_same_normal h N x h0]
  change (0-normCutSpatialPartial (Q i) x j+ -(Q i x*Q j x))+
    spatialNativeRicci h x i j=spatialNativeRicci h x i j-actualRecoveryHessianAxes N x i j/N x
  linarith only [T]

#print axioms actual_recovery_same_static_spatial_Ricci_at_written_normal_chart
end
end EMClassification.Tod3.Recovery