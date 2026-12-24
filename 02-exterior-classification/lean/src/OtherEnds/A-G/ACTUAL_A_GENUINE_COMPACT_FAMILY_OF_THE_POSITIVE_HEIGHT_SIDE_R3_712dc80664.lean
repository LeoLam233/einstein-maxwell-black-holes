import TOD6_OTHER_END_ACTUAL_UNIFORM_TRUE_DOC_HALF_TUBE_FROM_ORIGINAL_VISIBLE_SCREEN_ORBITS_AND_CROSS_PAIRING_WITHOUT_LAMBDA_OFF_AXIS_R4
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem ClassificationInput.other_end_actual_compact_family_of_displaced_screen_centers_with_an_actual_positive_radical_clock_pays_the_true_DOC_half_tube_without_renormalizing_the_transverse
    (H : ClassificationInput (M:=M) (S:=S)) {X:Type*} [TopologicalSpace X] [CompactSpace X]
    (b:X→M) (hb:Continuous b) (ho:∀ x, b x∈H.HplusClosed ∧ b x∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (k N : (x:X)→TVec (b x))
    (hRead:∀ x, ContinuousAt (fun y => chartForward (b x) (b y) (N y)) x)
    (hk:∀ x, H.g (b x) (k x) (k x)=0) (hF:∀ x, H.g (b x) (k x) (H.timeDirection (b x))<0)
    (hn:∀ x, H.g (b x) (N x) (N x)=0) (hC:∀ x, H.g (b x) (k x) (N x)=1)
    (γ:X→ℝ→M) (hγ:∀ x,γ x 0=b x ∧ ContinuousAt (γ x) 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ),γ x t∈H.HplusClosed) ∧
      ∃ c:ℝ,0<c ∧ MDifferentiableAt RModel STModel (γ x) 0 ∧
        (show SpaceTimeModel from mfderiv RModel STModel (γ x) 0 (1:ℝ))=c • k x) :
    ∃ ε>(0:ℝ), ∀ x (s:ℝ), |s|<ε → (H.actualExpBase (b x,s • N x)∈H.outside ↔ 0<s) := by
  choose c hc hD hPrice using fun x:X => (hγ x).2.2.2
  let clock:=fun (x:X) (t:ℝ) => t/(c x)
  let β:=fun x:X => γ x ∘ (clock x)
  apply H.other_end_actual_native_compact_screen_orbits_pay_the_DOC_side_without_an_off_axis_old_cut_label_or_a_graph
    b hb ho k N hRead hk hF hn hC β
  intro x
  let p:=b x
  let e:=extChartAt STModel p
  have hZ:clock x 0=0:=zero_div _
  have hRate:HasDerivAt (clock x) ((c x)⁻¹) 0:=by
    simpa only [one_div] using (hasDerivAt_id' (0:ℝ)).div_const (c x)
  have hT:Tendsto (clock x) (𝓝 0) (𝓝 0):=by simpa only [hZ] using hRate.continuousAt.tendsto
  have he₀:γ x 0=p:=(hγ x).1
  have hs:γ x 0∈e.source:=he₀.symm ▸ (mem_extChartAt_source p)
  have he:MDifferentiableAt STModel STModel e (γ x 0):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hs)
  have hEd:DifferentiableAt ℝ (e ∘ γ x) 0:=mdifferentiableAt_iff_differentiableAt.mp (he.comp 0 (hD x))
  have hJ:fderiv ℝ (e ∘ γ x) 0 (1:ℝ)=chartForward p (γ x 0) (mfderiv RModel STModel (γ x) 0 (1:ℝ)):=by
    rw [←mfderiv_eq_fderiv,mfderiv_comp 0 he (hD x)]
    rfl
  have hJ':fderiv ℝ (e ∘ γ x) 0 (1:ℝ)=c x • chartForward p p (k x):=calc
    _=chartForward p (γ x 0) (c x • k x):=hJ.trans (congrArg (chartForward p (γ x 0)) (hPrice x))
    _=c x • chartForward p (γ x 0) (k x):=(chartForward p (γ x 0)).map_smul _ _
    _=_:=congrArg (fun q:M => c x • chartForward p q (k x)) he₀
  have hb₀:β x 0=p:=(congrArg (γ x) hZ).trans he₀
  have hct:ContinuousAt (γ x) (clock x 0):=by rw [hZ];exact (hγ x).2.1
  refine ⟨hb₀,hct.comp (f:=clock x) hRate.continuousAt,hT.eventually (hγ x).2.2.1,?_⟩
  let A:=fderiv ℝ (e ∘ γ x) 0
  have dh:HasDerivAt (fun t:ℝ => e (β x t)) (A ((c x)⁻¹)) 0:=
    hEd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRate hZ.symm
  have hOne:(c x)⁻¹=(c x)⁻¹ • (1:ℝ):=by simp only [smul_eq_mul,mul_one]
  have hV:A ((c x)⁻¹)=chartForward p p (k x):=calc
    _=(c x)⁻¹ • A (1:ℝ):=(congrArg A hOne).trans (A.map_smul _ _)
    _=(c x)⁻¹ • (c x • chartForward p p (k x)):=congrArg (fun v:SpaceTimeModel => (c x)⁻¹ • v) hJ'
    _=_:=by rw [smul_smul,inv_mul_cancel₀ (hc x).ne',one_smul]
  exact hV ▸ dh

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_family_of_displaced_screen_centers_with_an_actual_positive_radical_clock_pays_the_true_DOC_half_tube_without_renormalizing_the_transverse
