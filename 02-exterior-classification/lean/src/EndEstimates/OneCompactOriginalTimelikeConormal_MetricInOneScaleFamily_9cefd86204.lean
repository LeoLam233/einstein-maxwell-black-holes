import C30RTod5TheActualNonstationaryExtremeHeightSourceIsTheSameSmoothMatrixCurrentDerivativeOfItsOwnOriginalTimeMetricJetR2
import C30RTod6TheGenuineFixedAlphaCoordinateChangeTransportsEveryOrderOfTheActualExtremeMetricRemainderAtItsOwnOriginalRateR2
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet
local notation "X" => Tod5PhysicalMatrixAndGraphSlope × Mat

/-- Use the real (unscaled-coordinate) time derivative of this specific
metric, with the full slope of the material graph. -/
def c30rTod6ActualMaterialMetricSlopeTimeJet (G:Cov2)(j:J):X:=
  ((G (actualGraphNativeFullJetEvent j),j.2.2),fderiv ℝ G (actualGraphNativeFullJetEvent j) (eAxis 0))

private theorem finiteCommonCompositePriceMH
    {A B:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    {ι:Type*}(f:B→ℝ)(U:ι→Set A)(K:ι→Set A)(V₁ T:Set B)
    (o:∀e,IsOpen (U e))(sub:∀e,K e⊆U e)(vo:IsOpen V₁)(tc:IsCompact T)(tv:T⊆V₁)
    (sm:ContDiffOn ℝ ∞ f V₁)(F:ι→A→B)(fs:∀e,ContDiffOn ℝ ∞ (F e) (U e))
    (maps:∀e,MapsTo (F e) (U e) V₁)(toK:∀e,MapsTo (F e) (K e) T)(n:ℕ)
    (price:∃D≥1,∀e x,x∈K e→∀j:ℕ,j≤n→‖iteratedFDeriv ℝ j (F e) x‖≤D):
    ∃C≥0,∀e x,x∈K e→‖iteratedFDeriv ℝ n (f∘F e) x‖≤C:=by
  obtain ⟨D,D1,dp⟩:=price
  have cx(j:Fin (n+1)):∃c≥0,∀x∈T,‖iteratedFDeriv ℝ j.val f x‖≤c:=by
    have cont:=((ContinuousOn.continuousOn_iteratedFDeriv sm vo (by simp : (j.val:ℕ∞ω)≤∞)).norm).mono tv
    obtain ⟨c,cb⟩:=tc.bddAbove_image cont
    exact ⟨max 0 c,le_max_left _ _,fun x hx=>(cb (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩
  choose c cp bd using cx
  let C:=∑j,c j
  have c0:0≤C:=Finset.sum_nonneg (fun j _=>cp j)
  refine ⟨(n.factorial:ℝ)*C*D^n,by positivity,?_⟩
  intro e x hx
  have xu:=sub e hx
  have fc:ContDiffOn ℝ ∞ (f∘F e) (U e):=sm.comp (fs e) (maps e)
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv (o e).uniqueDiffOn ((fc.contDiffAt ((o e).mem_nhds xu)).of_le (by simp)) xu]
  apply norm_iteratedFDerivWithin_comp_le sm (fs e) (by simp) vo.uniqueDiffOn (o e).uniqueDiffOn (maps e) xu
  · intro a ha
    rw [iteratedFDerivWithin_eq_iteratedFDeriv vo.uniqueDiffOn ((sm.contDiffAt (vo.mem_nhds (maps e xu))).of_le (by simp)) (maps e xu)]
    let j:Fin (n+1):=⟨a,Nat.lt_succ_of_le ha⟩
    exact (bd j (F e x) (toK e hx)).trans (Finset.single_le_sum (fun j _=>cp j) (Finset.mem_univ j))
  · intro j jl jn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (o e).uniqueDiffOn (((fs e).contDiffAt ((o e).mem_nhds xu)).of_le (by simp)) xu]
    exact (dp e x hx j jn).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D1 jl))

/-- The four spatial-time fluxes as well as the lower source have uniform
coefficients of every prescribed finite order.  No derivative in the scale
parameter is needed.  The input matrix reader is fixed by the metric and
the jet being tested, not selected to fit the coefficients. -/
theorem c30rTod6_the_same_actual_signed_four_current_and_original_nonstationary_time_source_have_common_all_finite_jet_prices_over_the_genuine_compact_metric_slope_and_time_chamber
    {ι:Type*}(G:ι→Cov2)(U K:ι→Set J)(o:∀e,IsOpen (U e))(sub:∀e,K e⊆U e)
    (S:Set Tod5PhysicalMatrixAndGraphSlope)(T:Set Mat)(sc:IsCompact S)(tc:IsCompact T)
    (regular:S⊆c30rTod5PhysicalSlopeCurrentRoom)
    (md:∀e j,j∈U e→DifferentiableAt ℝ (G e) (actualGraphNativeFullJetEvent j))
    (pos:∀e j,j∈U e→(c30rTod6ActualMaterialMetricSlopeTimeJet (G e) j).1∈c30rTod5PhysicalSlopeCurrentRoom)
    (inside:∀e,MapsTo (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) (K e) (S×ˢT))
    (smooth:∀e,ContDiffOn ℝ ∞ (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) (U e))
    (jet:∀n:ℕ,∃D≥1,∀e x,x∈K e→∀k:ℕ,k≤n→‖iteratedFDeriv ℝ k (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) x‖≤D):
    ∀n:ℕ,∃C≥0,∀e j,j∈K e→
      (∀i:Ix4,‖iteratedFDeriv ℝ n (actualGraphVerticalFrozenJetFlux (G e) i) j‖≤C) ∧
      ‖iteratedFDeriv ℝ n (actualGraphVerticalOriginalLowerSource (G e)) j‖≤C:=by
  classical
  intro n
  let D:=c30rTod5PhysicalSlopeCurrentRoom×ˢ(univ:Set Mat)
  have ⟨op,js⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have dope:IsOpen D:=op.prod isOpen_univ
  have ksub:S×ˢT⊆D:=fun a ha=>⟨regular ha.1,mem_univ _⟩
  let H:=fun e=>c30rTod6ActualMaterialMetricSlopeTimeJet (G e)
  have hits:∀e,MapsTo (H e) (U e) D:=fun e x hx=>⟨pos e x hx,mem_univ _⟩
  let F₀(i:Ix4)(a:X):=c30rTod5OwnMatrixConormalCurrent i a.1
  have sm(i:Ix4):ContDiffOn ℝ ∞ (F₀ i) D:=(js i).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  have src:=c30rTod5_the_universal_original_height_source_is_smooth_on_the_same_actual_matrix_conormal_room_with_any_physical_time_metric_jet
  have common(f:X→ℝ)(hf:ContDiffOn ℝ ∞ f D):∃C≥0,∀e x,x∈K e→‖iteratedFDeriv ℝ n (f∘H e) x‖≤C:=
    finiteCommonCompositePriceMH f U K D (S×ˢT) o sub dope (sc.prod tc) ksub hf H smooth hits inside n (jet n)
  choose C Cp hold using fun i:Ix4=>common (F₀ i) (sm i)
  obtain ⟨b,bp,paid⟩:=common c30rTod5MatrixCurrentTrueHeightSource src
  have sum0:0≤∑i,C i:=Finset.sum_nonneg (fun i _=>Cp i)
  refine ⟨(∑i,C i)+b,add_nonneg sum0 bp,?_⟩
  intro e j hj
  have eq (x:J)(hx:x∈U e): (∀i:Ix4,actualGraphVerticalFrozenJetFlux (G e) i x=F₀ i (H e x)) ∧
       actualGraphVerticalOriginalLowerSource (G e) x=c30rTod5MatrixCurrentTrueHeightSource (H e x):=
    c30rTod5_the_actual_tilted_graph_flux_and_true_height_source_are_those_of_its_very_same_physical_metric_and_written_time_jet (G e) x (md e x hx) (pos e x hx)
  have near:U e∈𝓝 j:=(o e).mem_nhds (sub e hj)
  constructor
  · intro i
    have germ:actualGraphVerticalFrozenJetFlux (G e) i=ᶠ[𝓝 j] F₀ i∘H e:=by
      filter_upwards [near] with x hx
      exact (eq x hx).1 i
    rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (hold i e j hj).trans ((Finset.single_le_sum (fun i _=>Cp i) (Finset.mem_univ _)).trans (le_add_of_nonneg_right bp))
  · have germ:actualGraphVerticalOriginalLowerSource (G e)=ᶠ[𝓝 j] c30rTod5MatrixCurrentTrueHeightSource∘H e:=
      by
        filter_upwards [near] with x hx
        exact (eq x hx).2
    rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (paid e j hj).trans (le_add_of_nonneg_left sum0)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_same_actual_signed_four_current_and_original_nonstationary_time_source_have_common_all_finite_jet_prices_over_the_genuine_compact_metric_slope_and_time_chamber
