import Harmonia.Examples.Foundation
import Harmonia.Examples.Distributed

open Harmonia

example : ∃ s, CS.Examples.counter.init s := CS.Examples.counter_initial
example : Distributed.Config Nat := Distributed.Examples.pair
