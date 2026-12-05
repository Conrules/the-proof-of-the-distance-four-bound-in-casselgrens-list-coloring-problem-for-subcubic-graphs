import Casselgren.Contract
import Casselgren.DP

/-!
Local facts retained after marked-diamond contraction and precoloring of
the remaining marked vertices. A port marks the edge originally incident
with the marked end of a contracted diamond. Sources represent remaining
marked neighbors of ordinary vertices.
-/

namespace Casselgren

universe u v w

structure ReducedRules {V : Type u} {Color : Type v} [DecidableEq Color]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : DP.Cover G Color) (Source : Type w) where
  contracted : Set V
  port : V → V → Prop
  support : V → Source → Prop
  subcubic : Subcubic G
  cliqueFree : G.CliqueFree 4
  feasible : K.DegreeFeasible
  two_options : ∀ v, 2 ≤ (K.lists v).card
  contracted_degree : ∀ v ∈ contracted, G.degree v ≤ 2
  marked_port : ∀ d ∈ contracted, G.degree d = 2 → ∃ z, port d z
  port_adj : ∀ {d z}, port d z → G.Adj d z
  port_ordinary : ∀ {d z}, port d z → z ∉ contracted
  port_options : ∀ {d z}, port d z → 2 ≤ G.degree z → 3 ≤ (K.lists z).card
  unique_port : ∀ {d e z}, port d z → port e z → d = e
  support_of_tight_two : ∀ v ∉ contracted, G.degree v = 2 → (K.lists v).card = 2 →
    ∃ q, support v q
  common_support : ∀ {a b q t}, G.Adj a b → support a q → support b t → q = t
  support_card : ∀ q : Source, Nat.card {v : V // support v q} ≤ 3
  no_supported_triangle : ∀ {a b c q}, support a q → support b q →
    c ∉ contracted → G.Adj a b → G.Adj b c → G.Adj c a → False
  no_port_near_support : ∀ {d z y q}, port d z → G.Adj z y → support y q → False
  ordinary_conflict : ∀ {a b : V}, a ∉ contracted → b ∉ contracted →
    ∀ {c d : Color}, c ∈ K.lists a → d ∈ K.lists b →
      (K.conflict a c b d ↔ G.Adj a b ∧ c = d)

end Casselgren
