import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2
import TOD4_HORIZONTAL_SHARP_ACTUAL_LORENTZ_FRAME_R3
import integration_tod3.StationaryActualTimeChartBasis

/-! The true ambient model used to evaluate the final graph is
Lorentzian before and after its same physical fixed-angle change.
Its clock-free rank term has the exact original determinant factor.
The genuine limiting tensor is obtained by the same nonlinear
coefficient read and coordinate pullback as all positive scales. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel
local notation "Mat₄" => (Matrix Ix4 Ix4 ℝ)
abbrev OriginalEndRankPrimitiveTuple := Prod Mat₄ (Prod SpaceTimeModel Complex)
local notation "P" => OriginalEndRankPrimitiveTuple

def actualOriginalAmbientRankPrimitives (p : P) : Mat₄ :=
  actualOriginalEndClockFreeWrittenAmbient (fun _=>p.1) (fun _=>p.2.1) (fun _=>p.2.2) 0

def actualOriginalAmbientRankGap (p : P) : ℝ := 1+chartB (fun _=>p.1) 0 p.2.1 p.2.1

theorem the_same_original_clock_free_rank_ambient_matrix_has_the_true_lorentzian_determinant
    (p : P) (sym : p.1.transpose=p.1) (negative : p.1.det<0)
    (gap : 0<actualOriginalAmbientRankGap p) (erg : p.2.2≠0) :
    (actualOriginalAmbientRankPrimitives p).det<0 := by
  let g := p.1
  let t := p.2.1
  let U := p.2.2
  let b := chartB (fun _=>g) 0
  have form : b t t= t.ofLp ⬝ᵥ (g *ᵥ t.ofLp) := by
    change chartB (fun _=>g) 0 t t=_
    simp only [chartB_eval,dotProduct,mulVec,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ortho (i : Ix4) : b t (eAxis i)=(g *ᵥ t.ofLp) i := by
    have S (j : Ix4) : g j i=g i j := congrArg (fun A : Mat₄=>A i j) sym
    change chartB (fun _=>g) 0 t (eAxis i)=_
    simp only [chartB_eval,mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    simp [eAxis,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm,mul_comm,S j]
  have axis (i j : Ix4) : b (eAxis i) (eAxis j)=g i j := by
    change chartB (fun _=>g) 0 (eAxis i) (eAxis j)=_
    rw [chartB_eval]
    simp [eAxis,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
  have qeq : sharpQ 1 (sharpNorm g t.ofLp)=1+b t t := by
    rw [form];simp [sharpQ,sharpNorm]
  have ceq : sharpC 1 (sharpNorm g t.ofLp)=2+b t t := by
    rw [form];simp [sharpC,sharpNorm]
  have literal : actualOriginalAmbientRankPrimitives p=horizontalSharpMetric g t.ofLp 1 (Complex.normSq U) := by
    ext i j
    change nativeOriginalEndCylinderRankForm b t (Complex.normSq U) (eAxis i) (eAxis j)=_
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
      axis i j,ortho i,ortho j]
    simp [horizontalSharpMetric,horizontalSharpBase,qeq,ceq,rankTerm_slot,smul_eq_mul,mul_assoc]
  rw [literal]
  have qp : 0<sharpQ 1 (sharpNorm g t.ofLp) := by
    rw [qeq]
    exact gap
  exact horizontalSharp_actual_negative_determinant g t.ofLp 1 _ sym
    qp (Complex.normSq_pos.mpr erg) negative

theorem the_full_original_clock_free_rank_ambient_read_is_continuous_on_its_true_positive_stationary_gap :
    let S := {p : P | 0<actualOriginalAmbientRankGap p}
    IsOpen S ∧ ContinuousOn actualOriginalAmbientRankPrimitives S := by
  intro S
  let R := NativeOriginalEndGramParameters
  let pack := fun (i j : Ix4) (p : P)=>(p.1,p.2.1,(fun k : Ix3=>if k=0 then eAxis i else eAxis j),p.2.2)
  have packC (i j : Ix4) : Continuous (pack i j : P→R) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨openG,main⟩ :=
    the_written_horizontal_matrix_is_continuous_in_its_same_native_primitives_where_the_original_rank_gap_is_positive
  have pre (i j : Ix4) : S=(pack i j) ⁻¹' {p : R | 0<sameEndCylinderOriginalNormGap p} := rfl
  refine ⟨?_,?_⟩
  · rw [pre 0 0]
    exact openG.preimage (packC 0 0)
  change ContinuousOn (fun (p : P)=>(actualOriginalAmbientRankPrimitives p : Ix4→Ix4→ℝ)) S
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  have pp : MapsTo (pack i j) S {p : R | 0<sameEndCylinderOriginalNormGap p} := fun _ hp=>hp
  have c : ContinuousOn (nativeOriginalEndSameScaledGram ∘ pack i j) S :=
    main.comp (packC i j).continuousOn pp
  have rd : Continuous (fun A : Matrix Ix3 Ix3 ℝ=>A 0 1) :=
    (continuous_apply (1:Ix3)).comp (continuous_apply (0:Ix3))
  have v : ContinuousOn (fun p=>nativeOriginalEndSameScaledGram (pack i j p) 0 1) S :=
    rd.comp_continuousOn c
  convert v using 1
  funext p
  change nativeOriginalEndCylinderRankForm (chartB (fun _=>p.1) 0) p.2.1 (Complex.normSq p.2.2)
    (eAxis i) (eAxis j)=nativeOriginalEndCylinderRankForm (chartB (fun _=>p.1) 0) p.2.1 (Complex.normSq p.2.2)
     (if (0:Ix3)=0 then eAxis i else eAxis j) (if (1:Ix3)=0 then eAxis i else eAxis j)
  simp

set_option maxHeartbeats 4000000 in
theorem the_original_fixed_alpha_ambient_limit_is_the_same_uniform_Lorentzian_rank_limit_after_the_actual_inverse_phase_change
    {I : Type*} (K O V : Set X) (Kc : IsCompact K) (Oo : IsOpen O) (Vo : IsOpen V) (sub : K⊆O)
    (f back : X→X) (fs : ContDiffOn ℝ ∞ f O) (bs : ContDiffOn ℝ ∞ back V)
    (map : MapsTo f O V) (inv : LeftInvOn back f O)
    (l : Filter I) (r : I→X→P) (r₀ : X→P)
    (rc : ContinuousOn r₀ (f '' K)) (conv : TendstoUniformlyOn r r₀ l (f '' K))
    (lor : ∀x∈f '' K,(r₀ x).1.transpose=(r₀ x).1 ∧ (r₀ x).1.det<0 ∧
      0<actualOriginalAmbientRankGap (r₀ x) ∧ (r₀ x).2.2≠0) :
    let G := fun n=>actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ r n)
    let G₀ := actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ r₀)
    ContinuousOn G₀ K ∧ (∀x∈K,(G₀ x).det<0) ∧ TendstoUniformlyOn G G₀ l K := by
  intro G G₀
  let S := {p : P | 0<actualOriginalAmbientRankGap p}
  obtain ⟨So,Scont⟩:=the_full_original_clock_free_rank_ambient_read_is_continuous_on_its_true_positive_stationary_gap
  have pc : MapsTo r₀ (f '' K) S := fun _ h=>(lor _ h).2.2.1
  have fC : ContinuousOn f K := fs.continuousOn.mono sub
  have Kf : IsCompact (f '' K) := Kc.image_of_continuousOn fC
  let v := fun n x=>actualOriginalAmbientRankPrimitives (r n (f x))
  let v₀ := fun x=>actualOriginalAmbientRankPrimitives (r₀ (f x))
  have vC : ContinuousOn v₀ K := (Scont.comp rc pc).comp fC (fun x hx=>⟨x,hx,rfl⟩)
  have vconv : TendstoUniformlyOn v v₀ l K := by
    have h := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
      (f '' K) Kf l r r₀ rc conv S So pc actualOriginalAmbientRankPrimitives Scont
    intro U hu
    exact (h U hu).mono (fun _ k x hx=>k (f x) ⟨x,hx,rfl⟩)
  let J := actualChartJacobian f
  have Jc : ContinuousOn J K := by
    apply continuousOn_pi.2;intro i
    apply continuousOn_pi.2;intro j
    exact ((actual_chartJacobian_smoothOn f O Oo fs i j).continuousOn).mono sub
  let P₀ := fun x=>(J x,v₀ x)
  let Pn := fun n x=>(J x,v n x)
  have diag : TendstoUniformlyOn (fun _ : I=>J) J l K :=
    fun _ h=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity h)
  have all : TendstoUniformlyOn Pn P₀ l K :=
    fun U hU=>tendsto_diag.eventually ((diag.prodMk vconv) U hU)
  let prod : Mat₄×Mat₄→Mat₄ := fun p=>p.1.transpose*p.2*p.1
  have prodC : Continuous prod := by
    unfold prod
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    have e (u v : Ix4) : Continuous (fun x : Mat₄=>x u v) :=
      (continuous_apply v).comp (continuous_apply u)
    have a (u v : Ix4) : Continuous (fun x : Mat₄×Mat₄=>x.1 u v) :=
      (e u v).comp (continuous_fst : Continuous (Prod.fst : Mat₄×Mat₄→Mat₄))
    have b (u v : Ix4) : Continuous (fun x : Mat₄×Mat₄=>x.2 u v) :=
      (e u v).comp (continuous_snd : Continuous (Prod.snd : Mat₄×Mat₄→Mat₄))
    exact continuous_finsetSum _
      (fun k _=>(continuous_finsetSum _ (fun j _=>(a j i).mul (b j k))).mul (a k j))
  have pcl : ContinuousOn P₀ K := Jc.prodMk vC
  refine ⟨?_,?_,?_⟩
  · change ContinuousOn (prod ∘ P₀) K
    exact prodC.comp_continuousOn pcl
  · intro x hx
    have xO := sub hx
    have yV := map xO
    have Df : DifferentiableAt ℝ f x := ((fs.contDiffAt (Oo.mem_nhds xO))).differentiableAt (by simp)
    have Db : DifferentiableAt ℝ back (f x) := ((bs.contDiffAt (Vo.mem_nhds yV))).differentiableAt (by simp)
    have germ : (fun y=>back (f y))=ᶠ[𝓝 x](id:X→X) :=
      (Oo.eventually_mem xO).mono (fun _ h=>inv h)
    have J' := actual_chartJacobian_unit_of_local_inverse f back x Df Db germ
    obtain ⟨s,n,q,u⟩ := lor (f x) ⟨x,hx,rfl⟩
    exact actual_coordinatePull_negative_det (actualOriginalAmbientRankPrimitives ∘ r₀) f x
      (the_same_original_clock_free_rank_ambient_matrix_has_the_true_lorentzian_determinant (r₀ (f x)) s n q u) J'
  · change TendstoUniformlyOn (fun n x=>prod (Pn n x)) (fun x=>prod (P₀ x)) l K
    exact the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read
      K Kc l Pn P₀ pcl all univ isOpen_univ (fun _ _=>mem_univ _) prod prodC.continuousOn

#print axioms the_same_original_clock_free_rank_ambient_matrix_has_the_true_lorentzian_determinant
#print axioms the_full_original_clock_free_rank_ambient_read_is_continuous_on_its_true_positive_stationary_gap
#print axioms the_original_fixed_alpha_ambient_limit_is_the_same_uniform_Lorentzian_rank_limit_after_the_actual_inverse_phase_change
end
end EMClassification.Tod3.C30RSeatFlux
