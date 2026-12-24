import GEODESIC_ACTUAL_LIGHT_CHAIN
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput


variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0}
namespace NormalLeg

variable (L : H.NormalLeg x0 x y)

noncomputable abbrev path (t : ℝ) := (L.arc t).1
noncomputable def physical := L.D.chart.symm ∘ L.path
noncomputable def lifted := L.D.lift ∘ L.path

theorem path_zero : L.path 0 = L.D.coord x := congrArg Prod.fst L.arc_zero
theorem path_one : L.path 1 = L.D.coord y := congrArg Prod.fst L.arc_one

theorem lifted_zero : L.lifted 0 = x := by
  rw [lifted,comp_apply,L.path_zero]
  exact L.D.back x L.src

theorem lifted_one : L.lifted 1 = y := by
  rw [lifted,comp_apply,L.path_one]
  exact L.D.back y L.dst

theorem path_cont : ContinuousOn L.path (Icc (0:ℝ) 1) :=
  fun _ ht => (L.arc_true.position_jet ht).continuousAt.continuousWithinAt

theorem lifted_cont : ContinuousOn L.lifted (Icc (0:ℝ) 1) :=
  L.D.cont.comp L.path_cont (fun _ ht => (L.arc_true _ ht).1)

theorem physical_cont : ContinuousOn L.physical (Icc (0:ℝ) 1) :=
  (continuousOn_extChartAt_symm L.D.center).comp L.path_cont
    (fun _ ht => L.D.sub (L.arc_true _ ht).1)

theorem physical_eq : EqOn L.physical (H.coverPoint x0 ∘ L.lifted) (Icc (0:ℝ) 1) :=
  fun _ ht => (L.D.project _ (L.arc_true _ ht).1).symm

theorem physical_jet (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    MDifferentiableAt RModel STModel L.physical t ∧
    velocity L.physical t = mfderiv STModel STModel L.D.chart.symm (L.path t) (L.arc t).2 :=
  inverseChart_velocity L.D.center (L.arc_true.position_jet ht) (L.D.sub (L.arc_true _ ht).1)

theorem physical_causal (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    FutureCausal H.g H.timeDirection (L.physical t) (velocity L.physical t) := by
  rw [(L.physical_jet t ht).2]
  exact (chartCausal_iff H.g H.timeDirection L.D.center _ (L.D.sub (L.arc_true _ ht).1) _).mp
    (L.arc_causal t ht)

theorem physical_null (hn : L.world = 0) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    H.g (L.physical t) (velocity L.physical t) (velocity L.physical t) = 0 := by
  rw [(L.physical_jet t ht).2]
  exact (chartB_physical H.g L.D.center (L.path t) (L.arc t).2 (L.arc t).2).symm.trans
    (L.arc_null hn t ht)

theorem velocity_zero : velocity L.physical 0 = L.k0 := by
  have h := (L.physical_jet 0 (left_mem_Icc.mpr zero_le_one)).2
  have he : (L.arc 0).2 = L.v0 := by rw [L.arc_zero]
  exact h.trans ((congrArg (mfderiv STModel STModel L.D.chart.symm (L.path 0)) he).trans
    (congrArg (fun q => mfderiv STModel STModel L.D.chart.symm q L.v0) L.path_zero))

theorem velocity_one : velocity L.physical 1 = L.k1 := by
  have h := (L.physical_jet 1 (right_mem_Icc.mpr zero_le_one)).2
  have he : (L.arc 1).2 = L.v1 := rfl
  exact h.trans ((congrArg (mfderiv STModel STModel L.D.chart.symm (L.path 1)) he).trans
    (congrArg (fun q => mfderiv STModel STModel L.D.chart.symm q L.v1) L.path_one))

include L in
theorem genuine_piece : ActualCoverProjectedPiece H.g H.timeDirection H.outside
    (actualPathClassProjection x0) x y :=
  ⟨L.physical,L.lifted,L.lifted_zero,L.lifted_one,L.lifted_cont,L.physical_eq,L.physical_cont,
    fun t ht => ⟨(L.physical_jet t (Ioo_subset_Icc_self ht)).1,
      L.physical_causal t (Ioo_subset_Icc_self ht)⟩⟩

theorem lifted_ordered {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hst : s ≤ t) : H.coverReach x0 (L.lifted s) (L.lifted t) :=
  actualCoverProjectedReach_orderedParameters H.g H.timeDirection H.outside
    (actualPathClassProjection x0) L.physical L.lifted L.lifted_cont L.physical_eq
    L.physical_cont (fun r hr => ⟨(L.physical_jet r (Ioo_subset_Icc_self hr)).1,
      L.physical_causal r (Ioo_subset_Icc_self hr)⟩) hs ht hst

theorem lifted_between (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    H.coverReach x0 x (L.lifted t) ∧ H.coverReach x0 (L.lifted t) y := by
  have h := L.lifted_ordered (left_mem_Icc.mpr zero_le_one) ht ht.1
  have g := L.lifted_ordered ht (right_mem_Icc.mpr zero_le_one) ht.2
  rw [L.lifted_zero] at h
  rw [L.lifted_one] at g
  exact ⟨h,g⟩

theorem lifted_injective : InjOn L.lifted (Icc (0:ℝ) 1) := by
  have he : EqOn (L.D.chart ∘ (H.coverPoint x0 ∘ L.lifted)) L.path (Icc (0:ℝ) 1) := by
    intro t ht
    have ht' : L.path t ∈ L.D.O := (L.arc_true _ ht).1
    exact (congrArg L.D.chart (L.physical_eq ht).symm).trans (L.D.chart.right_inv (L.D.sub ht'))
  have hv := (L.D.B.velocity_small L.src_mem L.dst_mem).trans (half_lt_self L.D.B.δ_pos)
  have hpath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      L.D.B.log (L.D.coord x) (L.path t) = t • L.v0 := by
    have hs : t ∈ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl ht
    have h := L.D.B.radial_path L.D.cone.spray L.src_mem hv t hs
    change L.D.ivp.exp (L.D.coord x,t • L.v0) = L.path t at h
    rw [←h]
    apply L.D.B.log_left L.src_mem
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)).trans_lt hv
  intro s hs t ht h
  have hst : L.path s = L.path t :=
    (he hs).symm.trans ((congrArg (L.D.chart ∘ H.coverPoint x0) h).trans (he ht))
  have h0 := congrArg (L.D.B.log (L.D.coord x)) hst
  rw [hpath s hs,hpath t ht] at h0
  exact smul_left_injective ℝ L.causal.nonzero h0

end NormalLeg
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.physical_jet
#print axioms EMClassification.ClassificationInput.NormalLeg.physical_causal
#print axioms EMClassification.ClassificationInput.NormalLeg.physical_null
#print axioms EMClassification.ClassificationInput.NormalLeg.velocity_zero
#print axioms EMClassification.ClassificationInput.NormalLeg.velocity_one
#print axioms EMClassification.ClassificationInput.NormalLeg.genuine_piece
#print axioms EMClassification.ClassificationInput.NormalLeg.lifted_ordered
#print axioms EMClassification.ClassificationInput.NormalLeg.lifted_between
#print axioms EMClassification.ClassificationInput.NormalLeg.lifted_injective
