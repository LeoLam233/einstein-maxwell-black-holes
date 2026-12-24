import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import GEODESIC_ACTUAL_WRITTEN_NEC
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import GEODESIC_ACTUAL_SPHERE_SCREEN_R2
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Function Filter
open scoped ContDiff Topology Manifold
namespace EMClassification
noncomputable section

/-- R(A,B)C with the first lower index of christoffel used
for C; this ordering matches the original ricci slot by slot. -/
def chartR (G : Cov2) (x A B C : SpaceTimeModel) : SpaceTimeModel :=
  fderiv ℝ (chartGamma G) x A C B - fderiv ℝ (chartGamma G) x B C A +
    chartGamma G x A (chartGamma G x C B) - chartGamma G x B (chartGamma G x C A)

variable (G : Cov2) (x A B C : SpaceTimeModel)

theorem chartR_same : chartR G x A A C = 0 := by
  rw [chartR,sub_self,zero_add,sub_self]

def chartR_first : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel where
  toFun a := chartR G x a B C
  map_add' := by
    intro a b
    simp only [chartR,map_add,add_apply]
    abel
  map_smul' := by
    intro a u
    simp only [chartR,map_smul,smul_apply,smul_sub,smul_add,RingHom.id_apply]

def chartR_middle : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel where
  toFun b := chartR G x A b C
  map_add' := by
    intro a b
    simp only [chartR,map_add,add_apply]
    abel
  map_smul' := by
    intro a u
    simp only [chartR,map_smul,smul_apply,smul_sub,smul_add,RingHom.id_apply]

def chartR_last : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel where
  toFun c := chartR G x A B c
  map_add' := by
    intro a b
    simp only [chartR,map_add,add_apply]
    abel
  map_smul' := by
    intro a u
    simp only [chartR,map_smul,smul_apply,smul_sub,smul_add,RingHom.id_apply]

theorem chartGamma_axes (k i j : Ix4) :
    chartGamma G x (eAxis i) (eAxis j) k = christoffel G x k i j := by
  rw [chartGamma_coord]
  have he (a b : Ix4) : eAxis a b = if b = a then 1 else 0 := rfl
  simp [he,mul_ite]

theorem chartGamma_outer (k i : Ix4) (v : SpaceTimeModel) :
    chartGamma G x (eAxis i) v k = ∑ l, christoffel G x k i l * v l := by
  rw [chartGamma_coord]
  have he (a b : Ix4) : eAxis a b = if b = a then 1 else 0 := rfl
  simp [he,mul_ite]

theorem actual_direction_slot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SpaceTimeModel → F} (h : DifferentiableAt ℝ f x) (v : SpaceTimeModel)
    {c : ℝ → SpaceTimeModel} (hc : HasDerivAt c v 0) (hc0 : c 0 = x) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm

theorem chartGamma_partial (hd : DifferentiableAt ℝ (chartGamma G) x) (k i j a : Ix4) :
    fderiv ℝ (chartGamma G) x (eAxis a) (eAxis i) (eAxis j) k =
      chartPartial (fun y => christoffel G y k i j) x a := by
  let r := fun t : ℝ => x + t • eAxis a
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r (eAxis a) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis a)).const_add x
  have hΓ := actual_direction_slot (F:=ConnectionSlot) x hd _ hr h0
  have hu := (hΓ.clm_apply (hasDerivAt_const (0:ℝ) (eAxis i))).clm_apply
    (hasDerivAt_const (0:ℝ) (eAxis j))
  simp only [map_zero,add_zero] at hu
  have hf := (axisRead k).hasFDerivAt.comp_hasDerivAt 0 hu
  have he : (fun y => christoffel G y k i j) =
      fun y => axisRead k (chartGamma G y (eAxis i) (eAxis j)) :=
    funext fun y => (chartGamma_axes G y k i j).symm
  have hh : DifferentiableAt ℝ (fun y => christoffel G y k i j) x := by
    rw [he]
    exact (axisRead k).differentiableAt.comp x
      ((hd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  rw [he] at hh
  have hw := actual_direction_slot x hh _ hr h0
  unfold chartPartial
  rw [he]
  exact hf.unique hw

theorem chartR_axis_trace (hd : DifferentiableAt ℝ (chartGamma G) x) (i j : Ix4) :
    ∑ k, chartR G x (eAxis k) (eAxis j) (eAxis i) k = ricci G x i j := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [chartR,PiLp.sub_apply,PiLp.add_apply,chartGamma_partial G x hd,
    Finset.sum_sub_distrib]
  rw [chartGamma_outer,chartGamma_outer]
  simp only [chartGamma_axes]
  ring

end
end EMClassification

open Set Function
namespace EMClassification
noncomputable section

variable {B : ChartBilinear} {k X Y : SpaceTimeModel}

theorem LightScreen.transverse (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) {t : SpaceTimeModel} (ht : B k t ≠ 0) :
    ∃ n, B k n = 1 ∧ B X n = 0 ∧ B Y n = 0 := by
  let u := (B k t)⁻¹ • t
  have hu : B k u = 1 := by unfold u;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  have hy := (hs Y X).trans h.XY
  refine ⟨u - B X u • X - B Y u • Y,?_,?_,?_⟩ <;>
    simp only [map_sub,map_smul,h.kX,h.kY,h.XX,h.YY,h.XY,hy,hu,smul_eq_mul] <;> ring

theorem LightScreen.decompose (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {n : SpaceTimeModel} (h1 : B k n = 1) (h2 : B X n = 0) (h3 : B Y n = 0)
    (w : SpaceTimeModel) (hw : B k w = 0) :
    w = B n w • k + B X w • X + B Y w • Y := by
  let F : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun a => a.1.1 • k + a.1.2 • X + a.2.1 • Y + a.2.2 • n
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro r a
        simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }
  have hX := (hs X k).trans h.kX
  have hY := (hs Y k).trans h.kY
  have hN := (hs n k).trans h1
  have hNX := (hs n X).trans h2
  have hNY := (hs n Y).trans h3
  have hYX := (hs Y X).trans h.XY
  have coef (a b c d : ℝ) :
      B k (F ((a,b),(c,d))) = d ∧ B X (F ((a,b),(c,d))) = b ∧
      B Y (F ((a,b),(c,d))) = c ∧ B n (F ((a,b),(c,d))) = a + d * B n n := by
    change let z := a • k + b • X + c • Y + d • n; B k z = d ∧ B X z = b ∧ B Y z = c ∧ B n z = a + d * B n n
    simp only [map_add,map_smul,smul_eq_mul,h.kX,h.kY,h.XX,h.YY,h.XY,hX,hY,hN,hNX,hNY,
      hYX,h1,h2,h3,hk,mul_zero,mul_one,zero_add,add_zero,and_self]
  have hi : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨⟨a,b⟩,c,d⟩ he
    obtain ⟨hd,hb,hc,ha⟩ := coef a b c d
    rw [he,map_zero] at hd hb hc ha
    rw [← hd,zero_mul,add_zero] at ha
    exact Prod.ext (Prod.ext ha.symm hb.symm) (Prod.ext hc.symm hd.symm)
  have hf : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
  obtain ⟨⟨⟨a,b⟩,c,d⟩,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=F) hf).mp hi w
  obtain ⟨hd,hb,hc,ha⟩ := coef a b c d
  rw [he] at hd hb hc ha
  rw [← hd,hw,zero_mul,add_zero] at ha
  rw [ha,hb,hc]
  change a • k + b • X + c • Y + d • n = w at he
  rw [← hd,hw,zero_smul,add_zero] at he
  exact he.symm

def axisTrace (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) : ℝ :=
  ∑ i, A (eAxis i) i

theorem axisTrace_pair (B : ChartBilinear) (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel)
    (v w : SpaceTimeModel) : ∑ i, B v (A (eAxis i)) * w i = B v (A w) := by
  conv_rhs => rw [← sum_smul_eAxis w]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

/-- Completeness on the null hyperplane suffices: no inverse matrix
or additional sign convention for the fourth basis vector is needed. -/
theorem LightScreen.trace_eq (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (A : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel)
    (hA : A k = 0) (hperp : ∀ u, B k (A u) = 0) :
    axisTrace A = B X (A X) + B Y (A Y) := by
  obtain ⟨n,h1,h2,h3⟩ := h.transverse hs ht
  have hslot (i : Ix4) : A (eAxis i) i =
      B n (A (eAxis i)) * k i + B X (A (eAxis i)) * X i + B Y (A (eAxis i)) * Y i :=
    congrArg (fun v : SpaceTimeModel => v i)
      (h.decompose hs hk h1 h2 h3 _ (hperp (eAxis i)))
  unfold axisTrace
  simp only [hslot,Finset.sum_add_distrib,axisTrace_pair,hA,map_zero,zero_add]

end
end EMClassification

open Set Function Filter Matrix
open scoped ContDiff Topology Manifold
namespace EMClassification
noncomputable section

theorem chartR_full_trace (G : Cov2) (x : SpaceTimeModel)
    (hd : DifferentiableAt ℝ (chartGamma G) x) (u v : SpaceTimeModel) :
    axisTrace (chartR_first G x u v) = (fun i => v i) ⬝ᵥ (Matrix.of (ricci G x) *ᵥ fun j => u j) := by
  have hslot (a : SpaceTimeModel) :
      chartR G x a u v = ∑ i, ∑ j, (v i * u j) • chartR G x a (eAxis j) (eAxis i) := by
    have h (L : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel) (w : SpaceTimeModel) :
        L w = ∑ i, w i • L (eAxis i) := by
      conv_lhs => rw [← sum_smul_eAxis w]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun _ _ => map_smul _ _ _)
    calc
      _ = ∑ i, v i • chartR G x a u (eAxis i) := h (chartR_last G x a u) v
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have h' : chartR G x a u (eAxis i) = ∑ j, u j • chartR G x a (eAxis j) (eAxis i) :=
          h (chartR_middle G x a (eAxis i)) u
        rw [h',Finset.smul_sum]
        exact Finset.sum_congr rfl (fun _ _ => smul_smul _ _ _)
  have he (k : Ix4) :
      chartR G x (eAxis k) u v k = ∑ i, ∑ j, (v i * u j) * chartR G x (eAxis k) (eAxis j) (eAxis i) k := by
    change axisRead k (chartR G x (eAxis k) u v) = _
    rw [hslot]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  change ∑ k, chartR G x (eAxis k) u v k = _
  simp only [he,dotProduct,mulVec,Matrix.of_apply,← chartR_axis_trace G x hd,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end
end EMClassification

open Set Function Filter
open scoped ContDiff Topology Manifold Matrix
namespace EMClassification
noncomputable section

theorem MetricConnectionAt.skew {G : Cov2} {x : SpaceTimeModel}
    (h : MetricConnectionAt G x) (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (A B U V : SpaceTimeModel) :
    chartB G x (chartR G x A B U) V + chartB G x U (chartR G x A B V) = 0 := by
  have hf : ContDiffAt ℝ (1+1) (fun y => chartB G y U V) x :=
    (h.B.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have he := hf.isSymmSndFDerivAt (by simp;decide) A B
  rw [h.second_slot hn A B U V,h.second_slot hn B A U V] at he
  rw [h.torsion A U,h.torsion A V,h.torsion B U,h.torsion B V] at he
  simp only [chartR,map_sub,map_add,_root_.sub_apply,_root_.add_apply] at he ⊢
  linarith only [he]

theorem MetricConnectionAt.perp {G : Cov2} {x : SpaceTimeModel}
    (h : MetricConnectionAt G x) (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (A B U : SpaceTimeModel) :
    chartB G x U (chartR G x A B U) = 0 := by
  have he := h.skew hn A B U U
  rw [h.symm _ U] at he
  linarith only [he]

def tidal (G : Cov2) (x k X : SpaceTimeModel) : ℝ :=
  chartB G x X (chartR G x X k k)

theorem LightScreen.ricci_trace {G : Cov2} {x k X Y : SpaceTimeModel}
    (h : LightScreen (chartB G x) k X Y)
    (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (hk : chartB G x k k = 0) {t : SpaceTimeModel} (ht : chartB G x k t ≠ 0) :
    tidal G x k X + tidal G x k Y =
      (fun i => k i) ⬝ᵥ (Matrix.of (ricci G x) *ᵥ fun j => k j) := by
  have hg := hn.self_of_nhds
  have hA : chartR_first G x k k k = 0 := chartR_same G x k k
  exact (h.trace_eq hg.symm hk ht (chartR_first G x k k) hA
    (fun u => hg.perp hn u k k)).symm.trans (chartR_full_trace G x hg.Γ k k)

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.written_tidal_trace_nonnegative
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (target : z ∈ (extChartAt STModel p).target)
    (k X Y : SpaceTimeModel) (h : LightScreen (chartB (coordTensor H.g p) z) k X Y)
    (hk : chartB (coordTensor H.g p) z k k = 0) {t : SpaceTimeModel}
    (ht : chartB (coordTensor H.g p) z k t < 0) :
    0 ≤ tidal (coordTensor H.g p) z k X + tidal (coordTensor H.g p) z k Y := by
  have hn : ∀ᶠ y in 𝓝 z, MetricConnectionAt (coordTensor H.g p) y :=
    ((isOpen_extChartAt_target p).eventually_mem target).mono
      (fun y hy => actualMetricConnectionAt H.g H.g_smooth H.lorentz p y hy)
  have hne : k ≠ 0 := by
    intro he
    rw [he,map_zero,_root_.zero_apply] at ht
    exact lt_irrefl _ ht
  rw [h.ricci_trace hn hk ht.ne]
  exact H.written_null_Ricci_nonnegative p z target k hne hk

end EMClassification
#print axioms EMClassification.chartR_same
#print axioms EMClassification.chartGamma_axes
#print axioms EMClassification.chartGamma_outer
#print axioms EMClassification.actual_direction_slot
#print axioms EMClassification.chartGamma_partial
#print axioms EMClassification.chartR_axis_trace
#print axioms EMClassification.LightScreen.transverse
#print axioms EMClassification.LightScreen.decompose
#print axioms EMClassification.axisTrace_pair
#print axioms EMClassification.LightScreen.trace_eq
#print axioms EMClassification.chartR_full_trace
#print axioms EMClassification.MetricConnectionAt.skew
#print axioms EMClassification.MetricConnectionAt.perp
#print axioms EMClassification.LightScreen.ricci_trace
#print axioms EMClassification.ClassificationInput.written_tidal_trace_nonnegative
